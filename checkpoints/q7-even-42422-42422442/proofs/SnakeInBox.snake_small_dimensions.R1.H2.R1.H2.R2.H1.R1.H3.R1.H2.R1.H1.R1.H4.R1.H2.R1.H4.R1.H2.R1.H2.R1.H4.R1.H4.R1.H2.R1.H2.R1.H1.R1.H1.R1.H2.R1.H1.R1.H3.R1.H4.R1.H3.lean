import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s20926 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783713201815928862) (lf 90117) (lf 90117)) (node (lf 31339370061861) (lf 9372026976508780085344) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510288981) (lf 9076870023447705403414) (lf 6510288981) (lf 6510288981)) (lf 141304224686273)) (node (node (lf 1006739467) (lf 1008922871206674472) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 8707610875103090622472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1876131) (lf 8781623047872106397734) (lf 1876131) (lf 1876131)) (lf 3490135)) (node (node (lf 79724190736521) (lf 8855337970971087274030) (lf 79724190736521) (lf 79724190736521)) (node (lf 15369609417) (lf 9076473702282449567758) (lf 15369609417) (lf 15369609417)) (node (lf 130857723322570) (lf 9076897092324469669996) (lf 130857723322570) (lf 130857723322570)) (lf 1335374)) (node (node (lf 253979) (lf 954868679756595264) (lf 253979) (lf 253979)) (node (lf 61028197523471) (lf 9002839851673342902292) (lf 61028197523471) (lf 61028197523471)) (lf 140753663525096) (lf 6715326497336932417564))) (node (node (node (lf 1409359877) (lf 900806792127774750) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 8559919828922833928200) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728715) (lf 1062939679261065252) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 95117487743109) (lf 6715398563727063498796) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639143) (lf 8707691939896383438856) (lf 12416639143) (lf 12416639143)) (node (lf 1908965) (lf 1044953867785797680) (lf 1908965) (lf 1908965)) (lf 3244399)) (node (node (lf 99516339626131) (lf 8855446057362144362542) (lf 99516339626131) (lf 99516339626131)) (node (lf 118210990497927) (lf 828740400520232974) (lf 118210990497927) (lf 118210990497927)) (lf 132507057627309) (lf 711647911196475408)) (node (node (lf 6509813789) (lf 9372026958916594040896) (lf 6509813789) (lf 6509813789)) (node (lf 12396716473472877395984) (lf 6125057705276382412822) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 13798700558169410289718) (lf 7822203199355556839452))) (node (node (node (lf 2617319431) (lf 9298239963929923944478) (lf 2617319431) (lf 2617319431)) (node (lf 11142049619144025096206) (lf 8559955857719852957704) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16980353181) (lf 9076689887159191650340) (lf 16980353181) (lf 16980353181)) (lf 3440941)) (node (node (lf 43433863553039) (lf 7896107278036934131756) (lf 43433863553039) (lf 43433863553039)) (node (lf 106115288719541) (lf 8781695088973470040072) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986798631) (lf 9076689898154307928120) (lf 7986798631) (lf 7986798631)) (lf 3408255)) (node (node (lf 47832446984211) (lf 112162266251316) (lf 47832446984211) (lf 47832446984211)) (node (lf 5973286921) (lf 8781695092272004923406) (lf 5973286921) (lf 5973286921)) (lf 132507192090799) (lf 783705505234534416)) (node (node (lf 1368227) (lf 131954818023496) (lf 1368227) (lf 1368227)) (node (lf 14295916693) (lf 891795194289455126) (lf 14295916693) (lf 14295916693)) (lf 114852675792889672121417788) (lf 9371810766343270563868))) (node (node (node (lf 13355901063) (lf 1008905279020367912) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 9445408580458776805384) (lf 62126769446959) (lf 62126769446959)) (node (lf 141302345490649) (lf 891803990382477350) (lf 141302345490649) (lf 141302345490649)) (lf 3522875)) (node (node (lf 9346855575561) (lf 6715425586424339398702) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581215) (lf 1044912086343614476) (lf 1581215) (lf 1581215)) (node (lf 108807456308923179341512744) (lf 9003056051943247773766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1008895937332641822)) (node (node (lf 188425) (lf 900819986267308086) (lf 188425) (lf 188425)) (node (lf 13758980235) (lf 8707601874500905631764) (lf 13758980235) (lf 13758980235)) (lf 7584210993) (lf 8265042144118633463824)) (node (node (lf 127005875364007) (lf 1080987063388209230) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 7969885235038023893014) (lf 119311441748167) (lf 119311441748167)) (lf 70927023841393) (lf 9372026939125384740892)))) (node (node (node (node (lf 1138821) (lf 9371729702649489375262) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 138554572243056) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441764553) (lf 7305658340891777351716) (lf 119311441764553) (lf 119311441764553)) (lf 1157564759124213952)) (node (node (lf 13624270987) (lf 14362001448) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 828737101985349640) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990891) (lf 9076861025044543668262) (lf 1990891) (lf 1990891)) (lf 3539291)) (node (node (lf 9731948680) (lf 9371864819434403758126) (lf 9731948680) (lf 9731948680)) (node (lf 125358554317000) (lf 6789140487533087719438) (lf 125358554317000) (lf 125358554317000)) (lf 62129722466349) (lf 1144037461594194016)) (node (node (lf 120956816359564) (lf 8265096213702441074752) (lf 120956816359564) (lf 120956816359564)) (node (lf 5302231057) (lf 8707754996888236507156) (lf 5302231057) (lf 5302231057)) (lf 2007157) (lf 8264852999531353325596))) (node (node (node (lf 10000343173) (lf 8855355976573503766558) (lf 10000343173) (lf 10000343173)) (node (lf 11611177100) (lf 6124958618387998687240) (lf 11611177100) (lf 11611177100)) (node (lf 8389369941) (lf 1153011673150652452) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 112711552868493) (lf 95669054717996) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 9445561702846107680776) (lf 135802102669463) (lf 135802102669463)) (node (lf 15906676901) (lf 1071984262045827120) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 117108525670533) (lf 131953073193006) (lf 117108525670533) (lf 117108525670533)) (node (lf 117661167575174) (lf 1071934784022118414) (lf 117661167575174) (lf 117661167575174)) (lf 9298240007368016167084) (lf 783705503087001616)) (node (node (lf 4362330129) (lf 112163608428616) (lf 4362330129) (lf 4362330129)) (node (lf 16309199059) (lf 7969732112650693017622) (lf 16309199059) (lf 16309199059)) (lf 1144050111280365750) (lf 9371729701549977747484))) (node (node (node (lf 4764852231) (lf 783720896249823272) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 9076464691784659927048) (lf 16040452263) (lf 16040452263)) (node (lf 6376054815) (lf 8781623046772594769956) (lf 6376054815) (lf 6376054815)) (lf 3211569)) (node (node (lf 81605370723245044590043142) (lf 7896125292435443646508) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12886417590) (lf 8781713103371979554824) (lf 12886417590) (lf 12886417590)) (node (lf 15638257863) (lf 9002983986652628320312) (lf 15638257863) (lf 15638257863)) (lf 3539327)) (node (node (lf 118209782145171) (lf 8265105214304626065460) (lf 118209782145171) (lf 118209782145171)) (node (lf 15638012103) (lf 7305586274501646270484) (lf 15638012103) (lf 15638012103)) (lf 1144046262788374758) (lf 9371729694952907980816)) (node (node (lf 88255274414891845003001860) (lf 9372081006510169096264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134704738771093) (lf 1071939182068629526) (lf 134704738771093) (lf 134704738771093)) (lf 1153060609204256988) (lf 7822338307344378200092))) (node (node (node (lf 2751602697) (lf 12214255656) (lf 2751602697) (lf 2751602697)) (node (lf 62125695672361) (lf 7305649318299359805448) (lf 62125695672361) (lf 62125695672361)) (node (lf 1153045214564942040) (lf 1071947978161651750) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 1140973577) (lf 9371756733043346669614) (lf 1140973577) (lf 1140973577)) (node (lf 2089143) (lf 9002839847275296391180) (lf 2089143) (lf 2089143)) (node (lf 132506789404873) (lf 9076861042636729712710) (lf 132506789404873) (lf 132506789404873)) (lf 1335336)) (node (node (lf 5972877321) (lf 12214452278) (lf 5972877321) (lf 5972877321)) (node (lf 15906480331) (lf 7969741118750436147220) (lf 15906480331) (lf 15906480331)) (lf 7584194609) (lf 954842291477528592)) (node (node (lf 1035927981061849222) (lf 1135039055815114830) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415303) (lf 8560262110191096102934) (lf 135804250415303) (lf 135804250415303)) (lf 70927023743041) (lf 783713199668396062)))) (node (node (node (node (lf 1204359) (lf 8264961087021922041886) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 738668406630473742) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311374647496) (lf 8781397866791225835556) (lf 119311374647496) (lf 119311374647496)) (lf 3547567)) (node (node (lf 81000833945388945089052676) (lf 1144037459110920232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152768102548) (lf 1062924286098276360) (lf 134152768102548) (lf 134152768102548)) (node (lf 1876069) (lf 1062950674377408560) (lf 1876069) (lf 1876069)) (lf 3178857)) (node (node (lf 14161191059) (lf 11677581358) (lf 14161191059) (lf 14161191059)) (node (lf 125358554316932) (lf 8707601871202370748430) (lf 125358554316932) (lf 125358554316932)) (lf 132507057873101) (lf 5829873768000938803216)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (node (lf 7583932489) (lf 8781623037976501747732) (lf 7583932489) (lf 7583932489)) (lf 1135041812513980628) (lf 864776894657396764))) (node (node (node (lf 11074117765) (lf 10603839518) (lf 11074117765) (lf 11074117765)) (node (lf 129753983254668) (lf 8707502788712033533960) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101305037) (lf 8707691955289546227748) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 112711552966797) (lf 8855247897879028072492) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 9002902895471056437256) (lf 3825655861) (lf 3825655861)) (node (lf 1892455) (lf 1108015258624950320) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 954862087519248530) (lf 100067638165556) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1646665) (lf 8781478919489890746382) (lf 1646665) (lf 1646665)) (lf 9298240007367613317292) (lf 79170072018960)) (node (node (lf 794653) (lf 1080973869248528456) (lf 794653) (lf 794653)) (node (lf 16309182611) (lf 9076536757075279380502) (lf 16309182611) (lf 16309182611)) (lf 9372058511608756486326) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 1080958476085461032) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365801) (lf 6789077433839769534472) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101321431) (lf 8707908128071660404772) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 96216999387271) (lf 11543363628) (lf 96216999387271) (lf 96216999387271)) (node (lf 11585104750432842235930) (lf 9076870015751124008968) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 16040911015) (lf 9076861034940148318264) (lf 16040911015) (lf 16040911015)) (lf 10939924496)) (node (node (lf 819742003734659206) (lf 9371954894725486215220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 128106595147913) (lf 9002686729286012026900) (lf 128106595147913) (lf 128106595147913)) (lf 1144046262788341934) (lf 819734302253563920)) (node (node (lf 1026915284114751620) (lf 9371954907919625748556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002018649834406036) (lf 7305739397988488773654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087) (lf 1144000075715428380))) (node (node (node (lf 110510650499207) (lf 12885426216) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446953) (lf 8781388844198808289288) (lf 62126769446953) (lf 62126769446953)) (node (lf 843877) (lf 7969822193439333613606) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 1140957193) (lf 8264961095818015064110) (lf 1140957193) (lf 1140957193)) (node (lf 1144019870683611294) (lf 9002677718788222386190) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 128108541542600) (lf 9076861052532334362712) (lf 128108541542600) (lf 128108541542600)) (lf 1008901984982138926)) (node (node (lf 729109) (lf 123157516910646) (lf 729109) (lf 729109)) (node (lf 14832738445) (lf 1044916484390125588) (lf 14832738445) (lf 14832738445)) (lf 132507192107241) (lf 116557896908816)) (node (node (lf 22542605918217) (lf 131955623329876) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061571222) (lf 8707908120375079010326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 70926889394241) (lf 1080950779504033822)))) (node (node (node (node (lf 1335443) (lf 864777995108745246) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1108015258960576620) (lf 26941055131685) (lf 26941055131685)) (node (lf 1810643) (lf 828752495148138532) (lf 1810643) (lf 1810643)) (lf 3293449)) (node (node (lf 95118293049483) (lf 16912449576) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 1152996279987863560) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315693605) (lf 972886377069330480) (lf 7315693605) (lf 7315693605)) (lf 3342697)) (node (node (lf 3557007381) (lf 116559910174766) (lf 3557007381) (lf 3557007381)) (node (lf 98531217785703672605851654) (lf 9445471634152094990350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104396091621) (lf 7822122127965194256400)) (node (node (lf 122056462221454) (lf 9298167925027583557696) (lf 122056462221454) (lf 122056462221454)) (node (lf 12396716473472877428808) (lf 9003074038853966594068) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 1135041811574325428) (lf 94568469331996))) (node (node (node (lf 1351813) (lf 117658348077086) (lf 1351813) (lf 1351813)) (node (lf 61026184060967) (lf 666607514862911496) (lf 61026184060967) (lf 61026184060967)) (node (lf 16980353237) (lf 8560181053094384680996) (lf 16980353237) (lf 16980353237)) (lf 3227943)) (node (node (lf 7527046286980775231620) (lf 8264961094718503436332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953542185) (lf 8707836055084459556872) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047274535) (lf 7969885253729721565240) (lf 7047274535) (lf 7047274535)) (lf 3416479)) (node (node (lf 3691241495) (lf 109963242962996) (lf 3691241495) (lf 3691241495)) (node (lf 57730333745223) (lf 8560262105793049591822) (lf 57730333745223) (lf 57730333745223)) (lf 62129856700463) (lf 94567664025616)) (node (node (lf 794689) (lf 117661166649416) (lf 794689) (lf 794689)) (node (lf 102762974726248130400632852) (lf 7969741119849947774998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926889558125) (lf 864776895597117468))) (node (node (node (lf 10134610055) (lf 95662746484776) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 8707538817509052563464) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843297) (lf 9003074047650059616292) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 783713206245908618) (lf 123156845821996) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 9076473701182937939980) (lf 8389107765) (lf 8389107765)) (node (lf 9076870068535266164902) (lf 8707836089169320017990) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620801191966)) (node (node (lf 963870386419851398) (lf 139650057355316) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 128107668906121) (lf 6789140490831622602772) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946225) (lf 7822284257551779889168)) (node (node (lf 30239724216359) (lf 14227767374) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106488855) (lf 8781478923887937257494) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529118) (lf 117658213859356))) (node (node (node (lf 900799099506311300) (lf 1080973869248479272) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494649641645491159056) (lf 6789149491433807593480) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 106994141370981130044981282) (lf 9076626837863919976486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293521)) (node (node (lf 3288473609) (lf 8855301942174068244526) (lf 3288473609) (lf 3288473609)) (node (lf 17248559289) (lf 6789077437138304417806) (lf 17248559289) (lf 17248559289)) (node (lf 109412288176133265261412394) (lf 9445795942803289505896) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1144009973803499566)) (node (node (lf 729097) (lf 8265042170506912530496) (lf 729097) (lf 729097)) (node (lf 6375989319) (lf 7305739396888977145876) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837160) (lf 138548129792016)) (node (node (lf 57727649128487) (lf 138552827412566) (lf 57727649128487) (lf 57727649128487)) (node (lf 1777753) (lf 8781713111068560949270) (lf 1777753) (lf 1777753)) (lf 141304359002337) (lf 8264916051025648255006))))) (node (node (node (node (node (lf 90119) (lf 8264925058224903012382) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 138553498501216) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973385289) (lf 9076897045045469675542) (lf 5973385289) (lf 5973385289)) (lf 141304224555201)) (node (node (lf 80396297311661228071944203) (lf 1080980466318344232) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 8781397851398063046664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925351) (lf 8707908129171172032550) (lf 1925351) (lf 1925351)) (lf 3277145)) (node (node (lf 79724123619464) (lf 109962840309806) (lf 79724123619464) (lf 79724123619464)) (node (lf 13758963845) (lf 9445408583757311688718) (lf 13758963845) (lf 13758963845)) (lf 1941613) (lf 14362632278)) (node (node (lf 1286173) (lf 1080969471202017344) (lf 1286173) (lf 1286173)) (node (lf 5302231113) (lf 9076626827968315326484) (lf 5302231113) (lf 5302231113)) (lf 7986913395) (lf 7084261378811794538524))) (node (node (node (lf 2483101701) (lf 109961766567966) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 8707493781512778776584) (lf 59926403915789) (lf 59926403915789)) (node (lf 122060556353738) (lf 1071946878650023972) (lf 122060556353738) (lf 122060556353738)) (lf 3244303)) (node (node (lf 112709673787525) (lf 7084333445201925619756) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639127) (lf 8781478916191355863048) (lf 12416639127) (lf 12416639127)) (node (lf 15638241445) (lf 1071975465952673840) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 117108525670547) (lf 123156980039726) (lf 117108525670547) (lf 117108525670547)) (node (lf 127007083520135) (lf 891790796242944014) (lf 127007083520135) (lf 127007083520135)) (lf 130307497500845) (lf 8264852992934283558928)) (node (node (lf 253969) (lf 138551351017536) (lf 253969) (lf 253969)) (node (lf 12396716473472743178256) (lf 738672805482364950) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 13798732086115580952630) (lf 7895990175650529263644))) (node (node (node (lf 4764803079) (lf 9372026940224896368670) (lf 4764803079) (lf 4764803079)) (node (lf 11142328842871013457958) (lf 8707529810309797806088) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1826911) (lf 9445624768634053771300) (lf 1826911) (lf 1826911)) (lf 3408175)) (node (node (lf 43433863667727) (lf 8265042159511796252716) (lf 43433863667727) (lf 43433863667727)) (node (lf 105565532897460) (lf 9003056017858387312648) (lf 105565532897460) (lf 105565532897460)) (node (lf 6912794663) (lf 8560262128882793775160) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 47832447049751) (lf 9298077846437966217268) (lf 47832447049751) (lf 47832447049751)) (node (lf 7047028745) (lf 9076861011850404134926) (lf 7047028745) (lf 7047028745)) (lf 132507192058031) (lf 7822203192758487072784)) (node (node (lf 1351717) (lf 9372026963314640552008) (lf 1351717) (lf 1351717)) (node (lf 121510599237781) (lf 972859988790083606) (lf 121510599237781) (lf 121510599237781)) (lf 114852565098911132447113276) (lf 8265042150715703230492))) (node (node (node (lf 13356032135) (lf 12080021544) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688721) (lf 6125057697579801018376) (lf 62125695688721) (lf 62125695688721)) (node (lf 141302345474265) (lf 972868784883105830) (lf 141302345474265) (lf 141302345474265)) (lf 3350935)) (node (node (lf 1140973581) (lf 810743595673223214) (lf 1140973581) (lf 1140973581)) (node (lf 2089153) (lf 1071933684510490636) (lf 2089153) (lf 2089153)) (node (lf 13282128667113555558440) (lf 9076843028238220197958) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 10940039198)) (node (node (lf 466967) (lf 8265042165009354391606) (lf 466967) (lf 466967)) (node (lf 128656552321162) (lf 8781388850795878055956) (lf 128656552321162) (lf 128656552321162)) (lf 7584194665) (lf 109960827043856)) (node (node (lf 819750800901554310) (lf 15033172046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311441748119) (lf 8560181045397803286550) (lf 119311441748119) (lf 119311441748119)) (lf 70927023841377) (lf 138548935098396)))) (node (node (node (node (lf 1204357) (lf 8264952079822667284510) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 139654083887216) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709622509769) (lf 7969741127546529169444) (lf 123709622509769) (lf 123709622509769)) (lf 9482770506746634698944)) (node (node (lf 111060205011083) (lf 1080987063388209192) (lf 111060205011083) (lf 111060205011083)) (node (lf 134702322458773) (lf 891787497708060680) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925283) (lf 891813885987192880) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 9731932296) (lf 963865983540903982) (lf 9731932296) (lf 9731932296)) (node (lf 116561924391044) (lf 7305649321597894688782) (lf 116561924391044) (lf 116561924391044)) (lf 68726792233005) (lf 16107462768)) (node (node (lf 14765236372) (lf 8855392024062220468288) (lf 14765236372) (lf 14765236372)) (node (lf 7583948873) (lf 9002902902068126203924) (lf 7583948873) (lf 7583948873)) (lf 68727329169461) (lf 8855148809891132719132))) (node (node (node (lf 11074084997) (lf 112160789856286) (lf 11074084997) (lf 11074084997)) (node (lf 15839109284) (lf 639585917098639368) (lf 15839109284) (lf 15839109284)) (node (lf 6241820701) (lf 7305739405685070168100) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 95118293049477) (lf 9297942734051098345516) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 7969885227341442498568) (lf 135801968320663) (lf 135801968320663)) (node (lf 2007269) (lf 1153049056546455600) (lf 2007269) (lf 2007269)) (lf 3277175)) (node (node (lf 117110136348821) (lf 139649654702126) (lf 117110136348821) (lf 117110136348821)) (node (lf 126457260597382) (lf 1152999578522746894) (lf 126457260597382) (lf 126457260597382)) (lf 8855504637150434525356) (lf 810727101253877776)) (node (node (lf 6510092319) (lf 9298077857433082495048) (lf 6510092319) (lf 6510092319)) (node (lf 14295916691) (lf 8560027923010472411158) (lf 14295916691) (lf 14295916691)) (lf 1144050111280234678) (lf 7084360458003596869660))) (node (node (node (lf 2617434119) (lf 864785690750451752) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 9445399573259522048008) (lf 131403384938639) (lf 131403384938639)) (node (lf 8523604047) (lf 9002983975657512042532) (lf 8523604047) (lf 8523604047)) (lf 3244337)) (node (node (lf 87420906365067) (lf 112161729380396) (lf 87420906365067) (lf 87420906365067)) (node (lf 12886417588) (lf 9003074032256896827400) (lf 12886417588) (lf 12886417588)) (node (lf 15638257831) (lf 9076770962947600744504) (lf 15638257831) (lf 15638257831)) (lf 3244417)) (node (node (lf 118208171532423) (lf 117659824472116) (lf 118208171532423) (lf 118208171532423)) (node (lf 13490512009) (lf 7969669061156398088212) (lf 13490512009) (lf 13490512009)) (lf 9372026984762366017710) (lf 7822230214356251344912)) (node (node (lf 99517413499013) (lf 13690847308) (lf 99517413499013) (lf 99517413499013)) (node (lf 16443482325) (lf 1098960780235505686) (lf 16443482325) (lf 16443482325)) (lf 140754468896988) (lf 112160655638556))) (node (node (node (lf 4899086345) (lf 900825483422728232) (lf 4899086345) (lf 4899086345)) (node (lf 35737416605713) (lf 7969732104954111623176) (lf 35737416605713) (lf 35737416605713)) (node (lf 140752589668572) (lf 1098969576328527910) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 139279) (lf 7527091332868290822190) (lf 139279) (lf 139279)) (node (lf 1433759) (lf 8707908114877520871436) (lf 1433759) (lf 1433759)) (node (lf 132506789388489) (lf 8707908156658962727000) (lf 132506789388489) (lf 132506789388489)) (lf 900814494413422636)) (node (node (lf 5973155863) (lf 8265096208204882935862) (lf 5973155863) (lf 5973155863)) (node (lf 13758980237) (lf 8781397857995132813332) (lf 13758980237) (lf 13758980237)) (lf 8657969257) (lf 1080943082922950672)) (node (node (lf 8486322024707295297670) (lf 17046683726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441649815) (lf 8781623039076013375510) (lf 119311441649815) (lf 119311441649815)) (lf 70927023611969) (lf 864777994169024542)))) (node (node (node (node (lf 1335431) (lf 8855256897381701435422) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 738668412469018638) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159866687688) (lf 9002758795676143108132) (lf 123159866687688) (lf 123159866687688)) (lf 3178761)) (node (node (lf 86321394720907) (lf 16107044904) (lf 86321394720907) (lf 86321394720907)) (node (lf 134152566636692) (lf 1071931485487235080) (lf 134152566636692) (lf 134152566636692)) (node (lf 7315726437) (lf 1071957873766367280) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 14161207443) (lf 1135002771931119662) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 8781388847497343172622) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 6641530507245635469328)) (node (node (lf 2080563215) (lf 9371909865326282195008) (lf 2080563215) (lf 2080563215)) (node (lf 5167980561) (lf 8707908119275567382548) (lf 5167980561) (lf 5167980561)) (lf 1135041812513980596) (lf 954848888546983964))) (node (node (node (lf 1155205) (lf 1144001175227056158) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 5534689829625983565832) (lf 1433647) (lf 1433647)) (node (lf 16980386013) (lf 8781478931584518651940) (lf 16980386013) (lf 16980386013)) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 98967589650476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953558569) (lf 9076689871766028861448) (lf 35737953558569) (lf 35737953558569)) (node (lf 7449944167) (lf 1153051255569743920) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 954862087049461892) (lf 7822284277342989189172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5973286983) (lf 7969885230639977381902) (lf 5973286983) (lf 5973286983)) (lf 1957999) (lf 9664004112)) (node (node (lf 4362313745) (lf 13422411848) (lf 4362313745) (lf 4362313745)) (node (lf 1089988771796639890) (lf 9445471638550141501462) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1024123) (lf 9297978754052024352796))) (node (node (node (lf 10134560903) (lf 11543085096) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 7305586267904576503816) (lf 35737416622125) (lf 35737416622125)) (node (lf 17114603743) (lf 8781695104366632828964) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 6420178585566483398790) (lf 8265096202707324796972) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362575917) (lf 9445804897225986129928) (lf 4362575917) (lf 4362575917)) (node (lf 16577781959) (lf 9076870042139403075640) (lf 16577781959) (lf 16577781959)) (lf 89620666974236)) (node (node (lf 963857191810515078) (lf 131953475846196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15638143177) (lf 9076473705580984451092) (lf 15638143177) (lf 15638143177)) (lf 1144045712696983726) (lf 100065222246416)) (node (node (lf 1026919682161262724) (lf 131955086458956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1761367) (lf 7969822184643240591382) (lf 1761367) (lf 1761367)) (lf 70927023792239) (lf 8855392004271011168284))) (node (node (node (lf 110510650499205) (lf 1135012667535654952) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695639569) (lf 9002749773083725561864) (lf 62125695639569) (lf 62125695639569)) (node (lf 876645) (lf 8560118003799113007142) (lf 876645) (lf 876645)) (lf 3342663)) (node (node (lf 3288473613) (lf 9371765740242601426990) (lf 3288473613) (lf 3288473613)) (node (lf 1581121) (lf 6051207674188580175886) (lf 1581121) (lf 1581121)) (node (lf 131957033582792) (lf 9445840970003470270552) (lf 131957033582792) (lf 131957033582792)) (lf 1080959579020197934)) (node (node (lf 3825377289) (lf 9371954895824997842998) (lf 3825377289) (lf 3825377289)) (node (lf 15906480269) (lf 1062930883168043028) (lf 15906480269) (lf 15906480269)) (lf 141303419363565) (lf 117657408552976)) (node (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076770979996205891734) (lf 8781695096670051434518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 70926084087873) (lf 10603528222)))) (node (node (node (node (lf 729663413244969092) (lf 8855301933377975222302) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 33538393350181) (lf 5239505895649074839560) (lf 33538393350181) (lf 33538393350181)) (node (lf 1810635) (lf 891802890870849572) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 112710479093899) (lf 17046683688) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 7305739390291907379208) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852564517) (lf 1044943972181000240) (lf 7852564517) (lf 7852564517)) (lf 3506539)) (node (node (lf 5704491029) (lf 8855401021365870575662) (lf 5704491029) (lf 5704491029)) (node (lf 98531217821732469624815622) (lf 747675606690611214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057823949) (lf 8264843985735028801552)) (node (node (lf 253981) (lf 9371954901322555981888) (lf 253981) (lf 253981)) (node (lf 12396644405983100600336) (lf 9076861015148939018260) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 2023543) (lf 6641611578635998052380))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 6789068426640514777096) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832803997) (lf 8707755005684329529380) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 1171471) (lf 8265006130714777223212) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 8781623031379431981064) (lf 4362543157) (lf 4362543157)) (node (lf 7449927751) (lf 8560181064089500958776) (lf 7449927751) (lf 7449927751)) (lf 3441021)) (node (node (lf 5838725143) (lf 7822338320538517733428) (lf 5838725143) (lf 5838725143)) (node (lf 48933166964745) (lf 8781623034677966864398) (lf 48933166964745) (lf 48933166964745)) (lf 69826438094895) (lf 6641611572038928285712)) (node (node (lf 303139) (lf 123158724870216) (lf 303139) (lf 303139)) (node (lf 14564368595) (lf 8781397859094644441110) (lf 14564368595) (lf 14564368595)) (lf 70926889558109) (lf 7822284264148849655836))) (node (node (node (lf 11208351879) (lf 1008901980485435432) (lf 11208351879) (lf 11208351879)) (node (lf 26941189333009) (lf 8781325793804024987656) (lf 26941189333009) (lf 26941189333009)) (node (lf 8657838169) (lf 9076861023945032040484) (lf 8657838169) (lf 8657838169)) (lf 3391803)) (node (node (lf 783713206245908614) (lf 9298167914032467279916) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107757) (lf 738667307924226060) (lf 8389107757) (lf 8389107757)) (node (lf 1908841) (lf 8781623065464292442182) (lf 1908841) (lf 1908841)) (lf 783715955963707422)) (node (node (lf 188437) (lf 8265006136212335362102) (lf 188437) (lf 188437)) (node (lf 1044953874296258696) (lf 7305649324896429572116) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584211049) (lf 8855301925681393827856)) (node (node (lf 88859811084653856798556166) (lf 1080981565829988430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426915254295) (lf 9002839852772854530070) (lf 65426915254295) (lf 65426915254295)) (lf 141304358953199) (lf 9298122869240100470812))) (node (node (node (lf 109960357789828) (lf 1008918473160097832) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 7305658325498614562824) (lf 3691421747) (lf 3691421747)) (node (lf 1892581) (lf 7969885243834116915238) (lf 1892581) (lf 1892581)) (lf 3342673)) (node (node (lf 139273) (lf 105564793733166) (lf 139273) (lf 139273)) (node (lf 17181450424) (lf 7305586271203111387150) (lf 17181450424) (lf 17181450424)) (node (lf 16040960235) (lf 9076870068527682142312) (lf 16040960235) (lf 16040960235)) (lf 12215148598)) (node (node (lf 729145) (lf 109964048269376) (lf 729145) (lf 729145)) (node (lf 7449731143) (lf 7969822183543728963604) (lf 7449731143) (lf 7449731143)) (lf 132507124990184) (lf 139647641436176)) (node (node (lf 31338833174537) (lf 139652339056726) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973401685) (lf 9003074039953478221846) (lf 5973401685) (lf 5973401685)) (lf 141304358904033) (lf 8855211861385427648542))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855220868584682405918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 139653010145376) (lf 57727649128485) (lf 57727649128485)) (node (lf 12691792317210438565960) (lf 747687701318516772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 141303419248833)) (node (node (lf 9597722763) (lf 14227767336) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 9002758780282980319240) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990887) (lf 8781695105466144456742) (lf 1990887) (lf 1990887)) (lf 3440987)) (node (node (lf 79724123619464) (lf 9371846805035894243374) (lf 79724123619464) (lf 79724123619464)) (node (lf 15369674957) (lf 6125057700878335901710) (lf 15369674957) (lf 15369674957)) (lf 68727060930637) (lf 1080987066810892384)) (node (node (lf 1946329101) (lf 12885540928) (lf 1946329101) (lf 1946329101)) (node (lf 6510207053) (lf 7969885233938512265236) (lf 6510207053) (lf 6510207053)) (lf 16577896691) (lf 7526983236581629083676))) (node (node (node (lf 2483134469) (lf 9298059819944828796958) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 5534662808028219293704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1810525) (lf 1098968476816900132) (lf 1810525) (lf 1810525)) (lf 3326223)) (node (node (lf 95118293082253) (lf 7895990184446622285868) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 9002839845076273135624) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443613413) (lf 1108004263508508720) (lf 16443613413) (lf 16443613413)) (lf 3342703)) (node (node (lf 117110136283283) (lf 9298167915131978907694) (lf 117110136283283) (lf 117110136283283)) (node (lf 127008023044231) (lf 972855590743572494) (lf 127008023044231) (lf 127008023044231)) (lf 139104127393965) (lf 86871082516496)) (node (node (lf 532511) (lf 139650862661696) (lf 532511) (lf 532511)) (node (lf 5839167571) (lf 6789140491931134230550) (lf 5839167571) (lf 5839167571)) (lf 140204310192311) (lf 8855220867485170778140))) (node (node (node (lf 1543626759) (lf 138549069316126) (lf 1543626759) (lf 1543626759)) (node (lf 11142328842871013457934) (lf 8781316786604770230280) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6376054863) (lf 8560262117887677497380) (lf 6376054863) (lf 6376054863)) (lf 3457327)) (node (node (lf 81605370651179753903570950) (lf 8855337969871575646252) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105565532897460) (lf 9076842994153359736840) (lf 105565532897460) (lf 105565532897460)) (node (lf 16040927463) (lf 8707836081472738623544) (lf 16040927463) (lf 16040927463)) (lf 3473791)) (node (node (lf 84023517546408279781031942) (lf 12080234548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57730333745161) (lf 675621311187435540) (lf 57730333745161) (lf 57730333745161)) (lf 140203773485231) (lf 8855220860888101011472)) (node (node (lf 29140078370853) (lf 138551887888456) (lf 29140078370853) (lf 29140078370853)) (node (lf 16443449557) (lf 1044917583901753366) (lf 16443449557) (lf 16443449557)) (lf 141304224719085) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 963870381587218472) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 738665108900970504) (lf 35737416605737) (lf 35737416605737)) (node (lf 1153045214564942040) (lf 1044926379994775590) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408193)) (node (node (lf 1140973577) (lf 8264952088618760306734) (lf 1140973577) (lf 1140973577)) (node (lf 1499311) (lf 7969822179145682452492) (lf 1499311) (lf 1499311)) (node (lf 13282160193960348811304) (lf 9445777909713082318918) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 1144003926154002462)) (node (node (lf 729111) (lf 109963377180726) (lf 729111) (lf 729111)) (node (lf 1679437) (lf 9002749779680795328532) (lf 1679437) (lf 1679437)) (lf 62129722695729) (lf 9298059812248247402512)) (node (node (lf 1035927981531652258) (lf 1144037459110920270) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 122610110881991) (lf 9076689879462610255894) (lf 122610110881991) (lf 122610110881991)) (lf 70927023841345) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 98966650126366) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 9372081028500401651824) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709622493385) (lf 8560036937906308562980) (lf 123709622493385) (lf 123709622493385)) (lf 3162371)) (node (node (lf 1155085) (lf 15033172008) (lf 1155085) (lf 1155085)) (node (lf 101167217803412) (lf 972852292208689160) (lf 101167217803412) (lf 101167217803412)) (node (lf 1990819) (lf 972878680487821360) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 1204243) (lf 1008901980485697582) (lf 1204243) (lf 1204243)) (node (lf 125358017413252) (lf 7969732108252646506510) (lf 125358017413252) (lf 125358017413252)) (lf 110016382146554406048989228) (lf 16912769148)) (node (node (lf 14765236364) (lf 116561118134336) (lf 14765236364) (lf 14765236364)) (node (lf 5302198289) (lf 9076689878363098628116) (lf 5302198289) (lf 5302198289)) (lf 139104664576181) (lf 86871887822876))) (node (node (node (lf 1122437) (lf 9298077834343338311710) (lf 1122437) (lf 1122437)) (node (lf 129753983254668) (lf 6789041405042750504968) (lf 129753983254668) (lf 129753983254668)) (node (lf 8389369933) (lf 7969822192339821985828) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 112710479093893) (lf 7527082324569524437036) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107986675685179542) (lf 8560181037701221892104) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16443547813) (lf 1071986461069115440) (lf 16443547813) (lf 16443547813)) (lf 3342711)) (node (node (lf 810733704834072708) (lf 9372080992216517935150) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1035945575462789254) (lf 7305739393590442262542) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9298240007368015970476) (lf 819734300642836496)) (node (node (lf 237585) (lf 963880277192065096) (lf 237585) (lf 237585)) (node (lf 16309215443) (lf 8781388851895389683734) (lf 16309215443) (lf 16309215443)) (lf 1112522164304265398) (lf 7527082315773431414812))) (node (node (node (lf 4764917767) (lf 918828887084204072) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 6051207670890045292552) (lf 16040452239) (lf 16040452239)) (node (lf 6375989279) (lf 9076770951952484466724) (lf 6375989279) (lf 6375989279)) (lf 3375413)) (node (node (lf 96216999387275) (lf 963864884029276204) (lf 96216999387275) (lf 96216999387275)) (node (lf 499763) (lf 9076861008551869251592) (lf 499763) (lf 499763)) (node (lf 16577847527) (lf 8781695115361749106744) (lf 16577847527) (lf 16577847527)) (lf 1008895936393117712)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107668906183) (lf 8707538824106122330132) (lf 128107668906183) (lf 128107668906183)) (lf 1080995317913796782) (lf 98965710602256)) (node (node (lf 810742502000967812) (lf 117661435084876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14832803989) (lf 1107967979624464406) (lf 14832803989) (lf 14832803989)) (lf 140754468831452) (lf 1080949679992717340))) (node (node (node (lf 4899282953) (lf 1008911876090232872) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446957) (lf 8560027915313891016712) (lf 62126769446957) (lf 62126769446957)) (node (lf 140752589668568) (lf 1153012772662280230) (lf 140752589668568) (lf 140752589668568)) (lf 3227975)) (node (node (lf 3288473615) (lf 819750794927980590) (lf 3288473615) (lf 3288473615)) (node (lf 2089135) (lf 9076861010750892507148) (lf 2089135) (lf 2089135)) (node (lf 131957033582820) (lf 8781695132953935151192) (lf 131957033582820) (lf 131957033582820)) (lf 11544059948)) (node (node (lf 172041) (lf 8855401025763917086774) (lf 172041) (lf 172041)) (node (lf 130305886871693) (lf 828743699055116308) (lf 130305886871693) (lf 130305886871693)) (lf 7584161841) (lf 9664315408)) (node (node (lf 26940786663461) (lf 117661971955796) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798002144061571270) (lf 9002983967960930648086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 70926889525345) (lf 86866653413406)))) (node (node (node (node (lf 1204363) (lf 100066161770526) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 1107986671322202139) (lf 3154485291) (lf 3154485291)) (node (lf 104576584825608356753915930) (lf 9076545771971115532324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211529)) (node (node (lf 95117487743115) (lf 1135039055815114792) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098979476296204436) (lf 1098953083654111240) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7852597349) (lf 1107986671322202160) (lf 7852597349) (lf 7852597349)) (lf 3228009)) (node (node (lf 115458788458643) (lf 8265096203806836424750) (lf 115458788458643) (lf 115458788458643)) (node (lf 47834058006599) (lf 9002749776382260445198) (lf 47834058006599) (lf 47834058006599)) (lf 139104127639725) (lf 7379400270195359711248)) (node (node (lf 10551960965571011592206) (lf 8855446067257749012544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7583932433) (lf 8781695095570539806740) (lf 7583932433) (lf 7583932433)) (lf 1135041812513849524) (lf 1080949679992406044))) (node (node (node (lf 11074183301) (lf 116558836432926) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 6051198663690790535176) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101304989) (lf 9002839860469435924516) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 7526974222789667537028) (lf 9297969755648862617644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362543159) (lf 9445624753240890982408) (lf 4362543159) (lf 4362543159)) (node (lf 7986815079) (lf 1108016358136594480) (lf 7986815079) (lf 7986815079)) (lf 3375485)) (node (node (lf 954862087519248516) (lf 8265006135112823734324) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7047028807) (lf 8560181040999756775438) (lf 7047028807) (lf 7047028807)) (lf 69826572574799) (lf 6420241635954756255760)) (node (node (lf 532497) (lf 1144024264971239496) (lf 532497) (lf 532497)) (node (lf 1744981) (lf 747680004737122326) (lf 1744981) (lf 1744981)) (lf 1040507) (lf 7379562406379015110684))) (node (node (node (lf 11208302727) (lf 1135001672419213352) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365777) (lf 7969669054559328321544) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101321375) (lf 9076843009546522525732) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 711647915559436422) (lf 8265105209906579554348) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8389140541) (lf 639588116121894924) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 9076897063737167347768) (lf 16577781927) (lf 16577781927)) (lf 864780749122306076)) (node (node (lf 963870386419851410) (lf 9298239976024551850036) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14564270217) (lf 9445408587055846572052) (lf 14564270217) (lf 14564270217)) (lf 1974385) (lf 7379562399781945344016)) (node (node (lf 8412526040113556504708) (lf 139651667968076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48934106587207) (lf 8560117995003019984918) (lf 48934106587207) (lf 48934106587207)) (lf 14093889002893577470046) (lf 116558702215196))) (node (node (node (lf 79174032212100) (lf 1144019866924613672) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446929) (lf 9445471630853560107016) (lf 62126769446929) (lf 62126769446929)) (node (lf 876647) (lf 8781478932684030279718) (lf 876647) (lf 876647)) (lf 3178833)) (node (node (lf 139277) (lf 864786791201767470) (lf 139277) (lf 139277)) (node (lf 8657575985) (lf 6124994650483552600078) (lf 8657575985) (lf 8657575985)) (node (lf 131957033566408) (lf 8781713156148537688168) (lf 131957033566408) (lf 131957033566408)) (lf 11678277678)) (node (node (lf 5972860937) (lf 131953610063926) (lf 5972860937) (lf 5972860937)) (node (lf 1062970472097464460) (lf 1071938082557001748) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419363561) (lf 123154966773776)) (node (node (lf 31339370061863) (lf 131955757547606) (lf 31339370061863) (lf 31339370061863)) (node (lf 9076798002144061472918) (lf 9076843001849941131286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14167680482238421401696) (lf 7527046288075924013086)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 630578717843881992) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827027) (lf 972867685371478052) (lf 1827027) (lf 1827027)) (lf 3490059)) (node (node (lf 112711552835723) (lf 1144052852273938472) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512781245968695318) (lf 7969822176946659196936) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15906709733) (lf 1071965570347876400) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 5704687637) (lf 117659421818926) (lf 5704687637) (lf 5704687637)) (node (lf 98531217821735768159698950) (lf 7969741115451901263886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091597) (lf 85771570872336)) (node (node (lf 2080612369) (lf 131954281152576) (lf 2080612369) (lf 2080612369)) (node (lf 12396716463577138528272) (lf 9076870022348193775636) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 69826975031351) (lf 6715398554930970476572))) (node (node (node (lf 1006706695) (lf 9298167906335885885470) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 7305577260705321746440) (lf 25841409253391) (lf 25841409253391)) (node (lf 16980353229) (lf 8781541981979301953572) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 25840603766799) (lf 8855301941074556616748) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 9076770936559321677832) (lf 3825639465) (lf 3825639465)) (node (lf 7449927719) (lf 8781541992974418231352) (lf 7449927719) (lf 7449927719)) (lf 3359103)) (node (node (lf 5838659591) (lf 8265060178308352278580) (lf 5838659591) (lf 5838659591)) (node (lf 57729259986953) (lf 9002983963562884136974) (lf 57729259986953) (lf 57729259986953)) (lf 110620845065368920025317422) (lf 6715398548333900709904)) (node (node (lf 319523) (lf 9298167929425630068808) (lf 319523) (lf 319523)) (node (lf 119311307530389) (lf 9076545764274534137878) (lf 119311307530389) (lf 119311307530389)) (lf 70926889558077) (lf 8855301932278463594524))) (node (node (node (lf 13355835527) (lf 1080959575597105192) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 9002686722688942260232) (lf 62125695688745) (lf 62125695688745)) (node (lf 794713) (lf 9076870031144286797860) (lf 794713) (lf 794713)) (lf 3440955)) (node (node (lf 783713206178758790) (lf 9371954890327439704108) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1581239) (lf 6789140486433576091660) (lf 1581239) (lf 1581239)) (node (lf 62129453998121) (lf 8707908146763358076998) (lf 62129453998121) (lf 62129453998121)) (lf 864780749256523806)) (node (node (lf 1543675913) (lf 8855301946572114755638) (lf 1543675913) (lf 1543675913)) (node (lf 5302231115) (lf 7969732111551181389844) (lf 5302231115) (lf 5302231115)) (lf 62129856913457) (lf 105562780467216)) (node (node (lf 88859811120682653817520134) (lf 14362001486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426780905495) (lf 9076626829067826954262) (lf 65426780905495) (lf 65426780905495)) (lf 17249067247) (lf 123155772080156))) (node (node (node (lf 109960827576454) (lf 1135019264605519912) (lf 109960827576454) (lf 109960827576454)) (node (lf 7717969971) (lf 7969741112153366380552) (lf 7717969971) (lf 7717969971)) (node (lf 1925349) (lf 8560181054193896308774) (lf 1925349) (lf 1925349)) (lf 3424597)) (node (node (lf 3288473609) (lf 9371810776238875213870) (lf 3288473609) (lf 3288473609)) (node (lf 581699) (lf 7969669057857863204878) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 9003083094431732973676) (lf 15906726091) (lf 15906726091)) (lf 1008911880586788928)) (node (node (lf 5973155849) (lf 918839882334961728) (lf 5973155849) (lf 5973155849)) (node (lf 5302181903) (lf 8560117993903508357140) (lf 5302181903) (lf 5302181903)) (lf 140753663541484) (lf 711654505716105244)) (node (node (lf 57728185999399) (lf 131956428636256) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510288983) (lf 9076861016248450646038) (lf 6510288983) (lf 6510288983)) (lf 141304358772929) (lf 94568603549726))))) (node (node (node (node (node (lf 1106053) (lf 95668115193886) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 9372081019704308629600) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709622509781) (lf 6789149506826970382372) (lf 123709622509781) (lf 123709622509781)) (lf 1157564759124345024)) (node (node (lf 13624254603) (lf 1008923970718318632) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 9445480638052814864392) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892515) (lf 9445777892120896274470) (lf 1892515) (lf 1892515)) (lf 3490139)) (node (node (lf 9731948684) (lf 112161863598126) (lf 9731948684) (lf 9731948684)) (node (lf 14295867525) (lf 738668407435853838) (lf 14295867525) (lf 14295867525)) (lf 68727060930605) (lf 15033720928)) (node (node (lf 10537304204) (lf 1144019866924728384) (lf 10537304204) (lf 10537304204)) (node (lf 7583948877) (lf 8560181044298291658772) (lf 7583948877) (lf 7583948877)) (lf 16443662547) (lf 711654508266242076))) (node (node (node (lf 9463472261) (lf 8265060166213724373022) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 6051171642093026263048) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820749) (lf 1107975676205858852) (lf 6241820749) (lf 6241820749)) (lf 3162391)) (node (node (lf 112710479126669) (lf 8264925065921484406828) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 9076626821371245559816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1941733) (lf 1062977062656868400) (lf 1941733) (lf 1941733)) (lf 3482023)) (node (node (lf 99516339626117) (lf 9371954891426951331886) (lf 99516339626117) (lf 99516339626117)) (node (lf 126458200129735) (lf 1044913185855242254) (lf 126458200129735) (lf 126458200129735)) (lf 9298240007368016167116) (lf 774698303698042896)) (node (node (lf 794655) (lf 9372081002112122585152) (lf 794655) (lf 794655)) (node (lf 14430150867) (lf 7305649325995941199894) (lf 14430150867) (lf 14430150867)) (lf 1144050111280365782) (lf 95667980976156))) (node (node (node (lf 2617368583) (lf 139648580960286) (lf 2617368583) (lf 2617368583)) (node (lf 11142328842871013425166) (lf 9002677715489687502856) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8523604055) (lf 8707836070477622345764) (lf 8523604055) (lf 8523604055)) (lf 3178801)) (node (node (lf 81605370723245044590043146) (lf 109962706092076) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12416630964) (lf 9445777875628221857800) (lf 12416630964) (lf 12416630964)) (node (lf 16577798375) (lf 8781623057767711047736) (lf 16577798375) (lf 16577798375)) (lf 3506559)) (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (node (lf 14564270279) (lf 6789077440436839301140) (lf 14564270279) (lf 14564270279)) (lf 140203773452463) (lf 95667175669776)) (node (node (lf 88255274378863047984037892) (lf 139651399532616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564368533) (lf 1062931982679670806) (lf 14564368533) (lf 14564368533)) (lf 141304224653533) (lf 918820091125661724))) (node (node (node (lf 2751537159) (lf 1008906378532012072) (lf 2751537159) (lf 2751537159)) (node (lf 26941055115281) (lf 6789140484234552836104) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709958095064) (lf 1062940778772693030) (lf 123709958095064) (lf 123709958095064)) (lf 3522881)) (node (node (lf 26939175854089) (lf 98967723868206) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499295) (lf 8707691942095406694412) (lf 1499295) (lf 1499295)) (node (lf 13282160193960214593576) (lf 9003074066341757288518) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 123156241842216)) (node (node (lf 3825393673) (lf 112162400469046) (lf 3825393673) (lf 3825393673)) (node (lf 7315496973) (lf 6789149498030877360148) (lf 7315496973) (lf 7315496973)) (lf 8657969261) (lf 112159850332176)) (node (node (lf 1035923583015338118) (lf 16107044942) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610110881943) (lf 9445624760937472376854) (lf 122610110881943) (lf 122610110881943)) (lf 70927023743073) (lf 9372080982320913285148)))) (node (node (node (node (lf 1138823) (lf 7084369466302363254814) (lf 1138823) (lf 1138823)) (node (lf 57728186064937) (lf 139654889193596) (lf 57728186064937) (lf 57728186064937)) (node (lf 123159866687700) (lf 8707610890496253411364) (lf 123159866687700) (lf 123159866687700)) (lf 3449251)) (node (node (lf 42334217707533) (lf 1135030259721961512) (lf 42334217707533) (lf 42334217707533)) (node (lf 134152768102564) (lf 1044909887320358920) (lf 134152768102564) (lf 134152768102564)) (node (lf 1089999768121016482) (lf 1044936275599491120) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195235)) (node (node (lf 10134659219) (lf 1080959575597367342) (lf 10134659219) (lf 10134659219)) (node (lf 125358554284164) (lf 8560027918612425900046) (lf 125358554284164) (lf 125358554284164)) (lf 139104396091627) (lf 17046986878)) (node (node (lf 120956816359564) (lf 8855401031261475225664) (lf 120956816359564) (lf 120956816359564)) (node (lf 7583948817) (lf 8560262109091584475156) (lf 7583948817) (lf 7583948817)) (lf 139104664330421) (lf 810733698323644444))) (node (node (node (lf 10000375941) (lf 1080950779504345118) (lf 10000375941) (lf 10000375941)) (node (lf 15839109260) (lf 8559928836122088685576) (lf 15839109260) (lf 15839109260)) (node (lf 15101305045) (lf 8560118002699601379364) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 112711552835717) (lf 8264952087519248678956) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515577) (lf 8707754990291166740488) (lf 1515577) (lf 1515577)) (node (lf 1876133) (lf 1099008059235991600) (lf 1876133) (lf 1876133)) (lf 3449251)) (node (node (lf 954848892909928580) (lf 8264961099116549947444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 126458200121478) (lf 7969822180245194080270) (lf 126458200121478) (lf 126458200121478)) (lf 9298226494919463764140) (lf 864770297587630096)) (node (node (lf 532509) (lf 1008916274136858696) (lf 532509) (lf 532509)) (node (lf 14430134419) (lf 9002749780780306956310) (lf 14430134419) (lf 14430134419)) (lf 1144050110474928310) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 1008900880973791272) (lf 4765048839) (lf 4765048839)) (node (lf 130853629116558) (lf 675614714117668872) (lf 130853629116558) (lf 130853629116558)) (node (lf 8523603999) (lf 9445705833427346587684) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 87420906365063) (lf 1080958476085739564) (lf 87420906365063) (lf 87420906365063)) (node (lf 499755) (lf 9445795890026731372552) (lf 499755) (lf 499755)) (node (lf 16040911047) (lf 9003056044246666379320) (lf 16040911047) (lf 16040911047)) (lf 1080953530431176720)) (node (node (lf 118209782145159) (lf 9298167918430513791028) (lf 118209782145159) (lf 118209782145159)) (node (lf 119310502125705) (lf 8781325800401094754324) (lf 119310502125705) (lf 119310502125705)) (lf 1144046262788374702) (lf 7084369458605781860368)) (node (node (lf 1026919682631049378) (lf 123158993305676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16443416725) (lf 1153003976569258006) (lf 16443416725) (lf 16443416725)) (lf 139104597410012) (lf 10469621788))) (node (node (node (lf 79791760605864921497911300) (lf 1080969471201902632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 8707601867903835865096) (lf 35737416572945) (lf 35737416572945)) (node (lf 140752589652184) (lf 7305739406784581795878) (lf 140752589652184) (lf 140752589652184)) (lf 3260743)) (node (node (lf 1140957193) (lf 7896026214343152943150) (lf 1140957193) (lf 1140957193)) (node (lf 2089119) (lf 6051198666989325418510) (lf 2089119) (lf 2089119)) (node (lf 1080992019110461640) (lf 9076843038133824847960) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 95668451000366)) (node (node (lf 466965) (lf 117659958689846) (lf 466965) (lf 466965)) (node (lf 15906611405) (lf 891794094777827348) (lf 15906611405) (lf 15906611405)) (lf 8657969201) (lf 1143993478645661712)) (node (node (lf 31338833174565) (lf 123159530176596) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191327264458147414166) (lf 9076770944255903072278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 70926889525313) (lf 963857187447570462)))) (node (node (node (node (lf 1335435) (lf 7527136360068471586846) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1108015258624950299) (lf 1417261) (lf 1417261)) (node (lf 1827037) (lf 9445480653445977653284) (lf 1827037) (lf 1827037)) (lf 3227913)) (node (node (lf 112709673787531) (lf 1144046255204073512) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1107960283043069960) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 1153022668266995760) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 1220629) (lf 8855392014166615818286) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848834) (lf 9076536752677232869390) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 130307900154029) (lf 702640711941718032)) (node (node (lf 10671546511) (lf 123158187999296) (lf 10671546511) (lf 10671546511)) (node (lf 7583899665) (lf 9003056024455457079316) (lf 7583899665) (lf 7583899665)) (lf 1103514964915290292) (lf 10469310492))) (node (node (node (lf 1220741) (lf 8855401012569777553438) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 6124985639985762959368) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804045) (lf 7969885242734605287460) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 7527046280383705464964) (lf 7379517379178834346028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655849) (lf 8560262102494514708488) (lf 3825655849) (lf 3825655849)) (node (lf 7047274567) (lf 1153052355081388080) (lf 7047274567) (lf 7047274567)) (lf 3391869)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (node (lf 4899528713) (lf 9076689875064563744782) (lf 4899528713) (lf 4899528713)) (lf 69826572574767) (lf 7084324422609508073488)) (node (node (lf 794641) (lf 8265105225299742343240) (lf 794641) (lf 794641)) (node (lf 64327403610133) (lf 7305658333195195957270) (lf 64327403610133) (lf 64327403610133)) (lf 2072701) (lf 7527136358968959959068))) (node (node (node (lf 13355786375) (lf 864786790262095912) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688749) (lf 8559964864919107715080) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038111) (lf 9445777891021384646692) (lf 14967038111) (lf 14967038111)) (lf 3506487)) (node (node (lf 783705509597364358) (lf 117659287601196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094074925) (lf 6789077436038792790028) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 8560262136579375169606) (lf 15503777959) (lf 15503777959)) (lf 10940022812)) (node (node (lf 963870385950048390) (lf 138550545711156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15638012041) (lf 738671705970737172) (lf 15638012041) (lf 15638012041)) (lf 7584211053) (lf 864770298527350800)) (node (node (lf 1368103) (lf 1080980466318344270) (lf 1368103) (lf 1368103)) (node (lf 65426915254343) (lf 8707691947592964833302) (lf 65426915254343) (lf 65426915254343)) (lf 14093889002893577404510) (lf 8855401011470265925660))) (node (node (node (lf 900799099506311300) (lf 109956397858856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494582086001678942224) (lf 747672308155727880) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 942183) (lf 9002839861568947552294) (lf 942183) (lf 942183)) (lf 3244369)) (node (node (lf 3288473613) (lf 8265006131814288850990) (lf 3288473613) (lf 3288473613)) (node (lf 11806492703664571351088) (lf 675618012652552206) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7449976939) (lf 9076861061328427384936) (lf 7449976939) (lf 7449976939)) (lf 1135002774548742190)) (node (node (lf 466953) (lf 138550679928886) (lf 466953) (lf 466953)) (node (lf 5302214727) (lf 1098959680723877908) (lf 5302214727) (lf 5302214727)) (lf 141303419347177) (lf 131951059927056)) (node (node (lf 26940786663433) (lf 9372026971011221946454) (lf 26940786663433) (lf 26940786663433)) (node (lf 9076798001593970114710) (lf 9445777883324803252246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304359002353) (lf 774706002561171486)))) (node (node (node (node (lf 872488965) (lf 9371810767442782191646) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 6789032397843495747592) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827019) (lf 1044925280483147812) (lf 1827019) (lf 1827019)) (lf 3195149)) (node (node (lf 86321394720901) (lf 6641611587432091074604) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512781245968597014) (lf 8560117987306438590472) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16443580645) (lf 1107994367903711280) (lf 16443580645) (lf 16443580645)) (lf 3162479)) (node (node (lf 46732801187861) (lf 9371909855430677545006) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023060679) (lf 8560036925811680657422) (lf 127008023060679) (lf 127008023060679)) (lf 139104396091565) (lf 6715326490739862650896)) (node (node (lf 4362330141) (lf 9298239982621621616704) (lf 4362330141) (lf 4362330141)) (node (lf 12396716473472877428752) (lf 9076897043945958047764) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 13798732086116386258998) (lf 783712102304301084))) (node (node (node (lf 1543577607) (lf 131951999451166) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7969660047360073564168) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738461) (lf 9002902910864219226148) (lf 14832738461) (lf 14832738461)) (lf 3375405)) (node (node (lf 43432789811215) (lf 105564659515436) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543145) (lf 8707908112678497615880) (lf 4362543145) (lf 4362543145)) (node (lf 7986798663) (lf 9002902921859335503928) (lf 7986798663) (lf 7986798663)) (lf 3383707)) (node (node (lf 5838921751) (lf 8855355988668131672116) (lf 5838921751) (lf 5838921751)) (node (lf 7047159881) (lf 9076770939857856561166) (lf 7047159881) (lf 7047159881)) (lf 110621361578709332299202606) (lf 7084333429808762830864)) (node (node (lf 1351843) (lf 9371954905720602493000) (lf 1351843) (lf 1351843)) (node (lf 16443416787) (lf 828744798566744086) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672658288700) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 954862082686615592) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 9076473698983914684424) (lf 35737416622097) (lf 35737416622097)) (node (lf 1056865) (lf 828753594659766310) (lf 1056865) (lf 1056865)) (lf 3506491)) (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (node (lf 1581231) (lf 828739301008605196) (lf 1581231) (lf 1581231)) (node (lf 13282160193960349040712) (lf 8781695123058330501190) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 89620801503262)) (node (node (lf 5972877333) (lf 105565330604086) (lf 5972877333) (lf 5972877333)) (node (lf 15772262603) (lf 8560027921910960783380) (lf 15772262603) (lf 15772262603)) (lf 8657969263) (lf 9371810759746200797200)) (node (node (lf 88859811120685952352403462) (lf 1144031961552699470) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151126) (lf 9445561710542689075222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105473) (lf 131951865233436))) (node (node (node (lf 109960827576452) (lf 639016) (lf 109960827576452) (lf 109960827576452)) (node (lf 1482805) (lf 8560036922513145774088) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 8560262118987189125158) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 401425) (lf 900815588220796974) (lf 401425) (lf 401425)) (node (lf 14295867593) (lf 8781325797102559870990) (lf 14295867593) (lf 14295867593)) (node (lf 16040943819) (lf 9076870070726705397868) (lf 16040943819) (lf 16040943819)) (lf 12886237248)) (node (node (lf 237595) (lf 112163071557696) (lf 237595) (lf 237595)) (node (lf 7449731087) (lf 8707691946493453205524) (lf 7449731087) (lf 7449731087)) (lf 140753663541480) (lf 6641539521041959993372)) (node (node (lf 57727112241161) (lf 9298240000213807661152) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973401673) (lf 9445795897723312766998) (lf 5973401673) (lf 5973401673)) (lf 141304224686305) (lf 9297933719155262193694))))))
set_option maxRecDepth 524288 in
private def p20926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c6f541c78932071a6c2c04f1b09079e0e081e683cb07040f241d5837e07520e9c1bf03a5073e0df81ce83a306fc0e841e38382078a0e6c1bf039934c602f8d309bd3017c6f44d2780c6349a687c43d1a1d38c6024804f160938be0c2871c9c5b032c00d4dab86960caa6a4c4cf0655077625b81dd1a9236aa6fac4a71be935e60e082491af119ae02a81e88c7b198c31e46358bb616aa0eec1bd05fa18d433581dd06360a5c1e981569c5700a402980771c53043c6ac801b014e10fc713c36106e9385e2668e169c4b00b41aa8dc89c4701d400480d69a6307041558d309c4337542704531887e14c20f4c1c103d12276269889c9c3f01846944e1d80c634a270dc111084536a61e68da89c3306f40ee4e178bb6169a70ac0e100dd07ae02f81c1055607aa709c2a51a8d374e0de8dd29c230f1c2084e0f89ae1a6233fc4150cfe1abc3424dc38972378234cc05d065d07a626a81e88c37186c34c84e08d4b01846e143bd877a108a350c4c900ae0caa1c0c237098606f417e83811c1e1a8435286a90cc619b431c8625063a077c0a180c89c1f0e0427b85590a791a76359869c9c1b00b403d46218d621882705c6a90d4135c66b8827684f306f413c46bf89421afa704c5fb1bc7114c23546bf878e378a32cc6bf0cb20b426f0c1bd03ee37822c2c5850b4d381e24e84fb0ae214aa702c4bb07020c62701c4c906a20caa691c1c11a451a3e2d0868f0c793806311866c9bff10ec0c44dfd88fa153213cc1db04f235c66b886349bf7132c6fcc3571bdd189e35886269beb00cc6fa4df785120f242cb4dc389920d346e14df586e60c32356c37106d6108a347c6630d5911e6359868f08f137ce29c8a0a9be313241a48def894213c20f4c2a703d1168e2b884c50a99167e6e8852688ef168c23b859e9bdb06f4260829b03b9378e01b8de29bd706f426181dc9bd3132c6a84de7899637960e081e89bc70d4c1874de1846e076a6efc2fd097e0f5c18d44e38d2e138a6eec00709560f141874ddb85c616aa6ecc4cd0b62375e244855287cf0f9c1f184229bab35843484dd38472076a6e8c4890b21373e3b687770a6a1dea1fac34b1ac90fce1f9841d07e934ce0318d329b9b12ac1e28d669b9712fc1ee831a8c331a2c30c4dc980a601ea6e3c49f09e1371631c86238d52188a6e1c3eb06593706005800702a136fe00381529b7b0d6403e4dbb80ba0caa6dcc42f1b6f11442334d2380c6348a44ec3e9064d05660ac85f10bd622720acc88f0bca22420aac159002205526dac2b915c536ce0df803103992b8e15f8936825b043c0964ae195c2156c5714db18b161f522ccc42f081a119a2cac59908fe1652298c09b031914b6298847d0a5936be21985ff08d536b623384530c0e11b26d5c4b709c536a61e084229b4f02140594da58aa615ea6d1c10f02a536860d1883e8d8b09142da86c48d33198c34c41c78376009411181c69b3f043c09945af810a02da2d5c5ab090a16ba6cec1231b2507ae26a81ea9b2b06dc6ca4d9b834606b43c64d99885e10c4188446f836e06d44cb446d88de105c23646618d920b4433486609b2f0a7436186558d5e19526cac1a31075364e21d818a9b230aa41f74d8f834606d440e4d8d835a06d43df4d8b88aa119a3c1c1b5034606b43c14d89836e06b43ee4d87810a03526b6c0431ad93616261831985fa0c626b9c0231ae5360e0758a2e9b0300dc0974d7f838213442474d7d82260f8c1d94d7b820e01f26bcc4d100aa079a6bbc07b00fa01440834d758776359a6b9c1bb066e07c402081c700de18ce31986b30c29192e354864a8cf31a2c33c4d718d62191a6b7cd610ce935b617e831900de19ac35886129ad7004400a80d49ad31aec33ec6af0cf9359e1aa8d65805a0c3a6b1c4c509d90c5e17e83169ac31ac43354d5f8376071a6aec16d02c205dc5a345878b0e108a6adc58f0b953566087812e9aaf0bbc17580da93ff0b6c28585c0933727fc4cd89950bc226624ffcd57140217944ff4d578bd217bc5034135887a1732098c131001604d203fc1bf005612b414381d280fb01fc003807c9aab00dc1854d5389420c226a8c1c1054a07a21e5c497038d0efe1df83cb0845353e24f84ec9a9b00dc0994d4b802a054a6a4c6b10d21351e08781569a8b06fc01c801a9a870e9c2114d41869234da69fc4a706de0c4234fc6b10d3d34f62578039061934ee35986329a7316142d64d3789920caa341c6a30d0534d625984b51969152627d85489a67135c1954d3189aa07a2697c10f02a134b621a818c825304a4091801a9a57134c1974d2989ae0cba693c1c109ae07aa365c6a90d95349621985cc9a47135c0f446818d1a1a02307c60f0cfd195e340868d0cad348621f818c9a0710fc6814d1f8882063268ec6510d5e1aea27ac47b0b5113ce279847b09e9346e24284890a91346623d847d0a91345e26685a89a2b1af435a4d13815a0632688c3610845343e29285ce9a1b016406a4d0b8cca0bda327c6b90c9d08c61d283de839702bc0e582308ccb1adc3324715835e06d438a455189560c3a2a7c6b10c69036e2a784830aa1036606c800f01b5199e36482f70c23184433346c58bae1a9e36286458d4e1912684c10f0035341e1d383d08d6f1ae435b46298d7e18a2682c6c70c5f1a3431746bd8d7e1af2681c0b10319) (ReplayFast.packedGroup 6 0x34a2189c0551a52306a13ec68d06260c7413e837986aa2c3213ec31d06620c4c5828b0706962c2c1ea8e3108ba395c1bb837b06f209f41ab8b0e84fb07e426181bd09ca1a4c34886950a9e35843658e1903b608cc11a827c87ab15b42b48561161e2c443588b128627139c18e80eb062630141ea835718190f56024837d066212dc2b683190cda197c1d0845d06aa302a189c31d06ae0c7419884e71c6e19cc31e866d0c46130c075804906fa0c4c11b83d5019214fc0fc8e5c86270c741898355183914fe35580c88627307c18e833109ce38dc33786830cda197c075837d06260fe422e817b0cf20e8460c802d06ca158c2ad856b1842308c61484a706220ed420281651a2616f429f44e7863a139c1a58c0889cf0c74273835906a230dc2ed831d09ce0d641a88c3700a605c46f08b5a935b05ec61549619a32358a273c31d06620d2c273482582ca2e8a355c1910d56077a410c17116ad1ac6262849d0ae213b2354c1930191139e72c8c1b09ce30e222fc45f07411a8e1aa834b186d19e66c28d6f0735196e24e84ec8c6b10c423245f59a3616c22edc3f91cfa2e9a2dec2a90c690ede1da8311094e12ac5b083b718b116ee249856309bd13e6253831088f3014c6d1445b899e0cba1eac0471c7509f614b831b16260bf45088a131bbe0f5458b84cd1bb234e42e885db162a2c6424a845b0bea16e42de85bb0cb60b4427c827d08f1189622e83a089cf394c2b6854f09cd17261d0867908e1104e2098b5d02f62d62209c16f02e230b218ec6a91cb61a8c18e8af302b6059457786bf16190c7618e8e5b0b920df420986b11741104e2e48e5b063a1a8c209837d0d61104e71b866d0cbe0df403e80df1ca213cc20985550c49172672d831d0d461a2c4108e69098a2e9c0c98dc702ca30fc61b84f3082610442ba85711cda10bc6218c3b0b9216e441248218d461a2c72d831d174e1ac64d6813f0276258417388208d471a8c72d8af302b605945778e1116191abe1e3830e8d47396c18e8e650a7e011403e80df020e1abc1be819302b605943518c0d180a1ac460546a386fa011471b866d0c46032411b8b571c223072312c459074114fe5d3837d1c890e0611b81da863b14fc18e86a316090c7672d853f15e60e040258e490d162c2c26184a11cc60d9403e80df0c4a104c2798df9162e11642aa84c507ba36d418e8d6f073d39267278d7b80ae383229fc53f0d5301546bd807a8a7f01f406f86a90702396c20984591cda392429f807d020e0df40c98e748c73188c3368639063a04fc0ef4e7589e601f46fc8e631bea1314053857d0f0e18140d788189cc700b472fc4a1061914fe024837d09e615545d0802d094237e4261830d0c4a13141b28bb1175a0e7c11f86750a9e358434f81df063a167429f4e498702396c7328ba702b638445ad46a99cca0e0472d8e5f1c22056c35443818d460e047248b0d0d160ccc58546a3805a19ee02a807a8c4b131c27843819cb63994351807d01be00b4250830d06ca398c73a81071bea18941998c0b188e0e0433d8c488c4b064c0228c091cd630ec11b85690c4a39a433dc4c509e11896064839f0c4a19ea73ec165186d39461be8ba9174211747288e369bab12dc2b683191baa11c273dc3dd189939e65d483d7176139167228ba08d5f39643574e45808e2e9c5d58ba303f2391273bc087016939d660e8333183539ce26385848d731ae46178c0703f230624d7c9af1cda2082738c41f08cd39be1ec83db1881139e348847189ce11c42724e6d88aa0662735c45d186d39a61bf837d1879399e1e785509ccb015c194468b80ae1a2a731cba906662e9a730c3610115397e5d58335174d39760c98baa9cb737246bdc0271af5396661c8c0903f2306a728c4f30cda155472846af98722c2c6048c1b0d5e12e4729854f0d2213842498df51875395e7258d849cab12dc18c4e53808e08dc25c81da9ca3197c1d046798cf21a5a727cb0f066a2c2a726c4b70ada0c64725cd6f07413926586833f161d3716023823703b637140644e478ada15846294e45898608dc4ffc9ff1b09390e253830c8d6312dc2b686b09c8315d42794d139a26307271fc20f183938f6049801a9c7738dc261823713fd38e630282fa9bc3043c6d182e702ad372e26285489b8710d40c44db586fa0dec58946a38d4630dc19a8c449a270f5c61349ff8ce618f40ed46b98d72307c0fa8c0c8d7307f41078c048d6713440f346b1863219b432f83a108b2104a357cc1b0ada30e2355c29702a91aa65af833516b51a8e19f833318711a6e26b832c8d1b03ac07f8b068d1713241964381808e0e02344c03d1b851a1e0208de08d0b0bf46e543cb85e636d20ddc1bb079519a62d989fe8cc710fc68945c38b66170a0e4c1bb039106560c0819483bf06f40ef431b85fa0c6a0edc1bd03b517662da85d88bab16d42ea45bf8b6616fa18ec2fd063917062d985c08baf16d42eb46318cd218c232dc68d0cb5020e34680828c4b198c31246718d1619c2328c6af0ca1183635c860c8cef1a8c355465f8d5219da30fc6b30c3d0016358800489f31a6c27c44158d12105232ec6850829196e343841485a3197c168461d8cba0b42306c65b05a1020e30e8082800b18340024e378986013c1be83189c6b133c1934e0580923812719c4351b1536e62038db89bd7)) (q (ReplayFast.packedGroup 6 0x74a586c4bd0d0d05ce0018acd02fa05cc67886bf17352c2e25d801f01e20dec6b64b0986be1402579c17919e1230e00181771599070e250835309e101160e188c319ee000c5668cb103ee08341018c8919a2316c6f48035008a2ff2577c003159a05740ba8bfd0d4a33c2509c4cb09e128460b08bfc8d57000c56684a303a628445fe86ab00be16f2508c003159a059c0ae8cd1050a2e6a4d7c3490619230e00188c31599231626b81e69187084465841c380062b340e18c5b040632c2460c003066e2b3231cc00302c22b320e1c003159a18e466881c30d5732240fb8cb08c73000c566820d1961070e6588003159a084467b84a31bd2074c5fe8285008b05745cd4003996201140e1863906b233dc0fc8c891af2011431c834f19d20cc44608027038632c41ac8cf703f2322402a807502022d0c02484b706fa0c64336862301be27fc67f823b034e000a31cc8c1004e32c403d807d1b9200ec02b805500a2037c5fe8ce919122d0c261823706fa18e427341c3808a23040e18ce900ae009c1a7807a838723040138045038612dc2618cf719120d6433d41c39182009c0228cb1038633dc1ac8dbd01be040403d8dc9168601545fe837d0326371464441c399621aac0e1805500a232245a18e530a9e1a4446141c39182009c0e1807a918715b419a84e09183011401683551aed21de71083188dd7009410e8d5e8d57011424a8dcd1a01197633e865c8d2712b40e941c386aa01160e1834b0089172620b83f0808b070c02b804518b600ac03d41c38b9233c467481c319ee0ce435580df196204045a1804908ba27fa2e4c22f0b91070e6748cf10666011462d802b03861a4c5a186cb80a201ea349c04518b637ec64484a3038633a435580df19e232c41be845d1cae15542b084ef098a33fa335c4a303a117260228c5b00561a8a0e1cce90d56037c67881c31686012422e8a108387011462d802b0d5612bc0e88101045d01163558cf11962070c022810115da08b4012821d0b9233a4199866b06ae33dc10284970ada06ec25b86859a761a4c270466b99e21aac0228101038608b46588aed043a1724674833308ba014401688c10dd6230c5fe817117360de46dc8e2b06151726028834b1a9234dc6588cff0ac233dc2bd833f11890116658804517fa1b2c5a18cf108ba014c2e480470092322467484d71b55172602986ab01be28442e4837d06fe1a1467445c98d56037c508805319e2172467b8d3719d20ccc43b45c98d56037c6788cb1067e15b42e444718d2e11c2022cb430d56037c678804508ba28445098cf715de26bc199866a935f11740c98137135d2bbe1be866a94271aac06f8b43008a33c422e8a11032604dc658833f13fe33a402b89af06fe1a12508ccb106620d2c1ab8ce919ee27fe1be8e4c918304dc6788ce907e60f6419988c0935b107423346cb840a07b41008cf7191237a466846ab805a1a8435546b187b20ccc18d46ab97fa059467846a9895e074a351c4af03a11a8602980748d1b00ac0e646859a9233fa335c6a119d1189602b8e028b7715b4658445f897207fc0ed43d58ca60a721e1c4c3009e08e41bd89fe877b14842bd4379821e38b46d1424b84961aca18ece7907b239ea155c3c3077909f634682ab04fa2bcc18e816516190c761aa831c84fb0aac1ea8b0b04fa0c741bc833108be2c3c6f485ba88bf34c458b83d708ba12fc02a845f09a2379415285bb82f62c2222fcb131b6a156c7258316876f0f645d24313821e3532064c56d0ab6308a063c4d503cd000e0648003018d0aae075827d055619ac1db831300920df402a831d0662117c1ac84cb1bd231340f38ba9046616ea22fc3b706260c741aa845e8b77139c700868488e735bc18c445f80920df41988c45096e0c643368d610cbe1a442dd8c47094e11cc627856b08bd11ce25b837d00920c646b086910b76311c3368e0b0cbe30742b684df073a11cc24a8365189617143128c4909f615cc2934625847614f2155c0eb04fa015415585bd8996176a1fcc02700e90aae189827d00aa0c7419883f9185e0aac60f85bd09a2176e0f382e51bc916f61be8c531c8e392c70242ab862601241be827d00aa0c741988c1f0b7a0c6425884bf1bca31541558163175516f6024837d04fa015433686230bb613440f382330b79176e024837d18a608ec2dec1a701910fe61db8313063a0df4024835506620fe461644b5879e0c421fcce3f183a375462243b7863a0edc13e805507f20d5c0b281711756384c5af43f9863a0edc1ab817b185d0ede189804906fa09f418e8331096e0c64336866f1ac2197c341869107f203ac18e8331096e16ec312827d0cd601542b6855b076e13446f282a510490ede016827d00aa0c741988c5d08ba0f5c1cd8165080a0d945d68de1076d0fe6075837d009212dc18c866d0cbe0fe42b6862487f312dc1be8049063219b432f83f90ab61892209c4830a4d0fe61be8049063219b43118055096a079c11980c90322209402a83f91b46104a25ac4d102f630ca189c31d0d4609f418983d5187226b46f485da86270c7413e831301da15b41ea8055066226b43358c41096a16f473484d11bca0a942ed45bd87f239ac1d085db0cea197c152869f0d2a37940f184df09a208cc239853d187914fe7378ba689cf01143544313862609f21eac27d00aa) (q (ReplayFast.packedGroup 6 0x1382002c003159a21dc0418ce90122001400e80010102322426180e100062b340108c5b0046010402280bb0a66285c50c806f0c2a184c69d854f1abe07246f581db05ae09ec10a860d0c86091412b83cf06a633da048c0050042316c24b8cf706a6020e0488cf0800b008462d801d01ca33dc26280050936371c6804005803a039467b80ef196200040408c890986000c5668041008a03840108c5b004603f403786130a9e076c11a8d61063637ac30a8d3b1ada0ddc2ba82fd037a02ec50b8a191ae60724375821b04a609ec30e82d110d6195404182fb000a0abc0a0829c81df039467b801d098a128427740e58002008462d801d010232240018acd00820114072855501f60f3a072c0e1008a16ec43c40e18002007419880c5118233a2062c05d1a91008600e8003159a031401083311a920cdc6744021818a00740108ce91a920d1c0708b9b00062b3401a8cf1095e074c142817d19a10386062802119d20074267832f00062b340ba8cf107d616f2010c14501c233dc01a8b13004103860018acd01c205dc66840e180062b34070828502da2e6a070c63917fa05140628003159a00740008081191201040228035021e074c24881dc818b000c566800100b22842040c05b049500864618cd0800300841248c8900062b345a1803d142e286401b808101c2024467886bf19ee000462d8023018a039432540c5892e008c25c803d0c2a184c69d854f03760724344845f1c3209ec16b823d0cb218fc112400184923224010803701c2024467886bf19ee12e41e38003159a2d0c01e84af0966138c187836519d20cc471b837d01d219b46b686790c4600040d380c481c300841248c8900062b340f881fb03fe316c6688b1319ed02460018179159902060108037049232245a18003159a0cec67b81ff097203bc7338d01092a020467883450219020619d8cf7004200dc0778e671a0212541248c890972000c56681ff1686038404083c7061e0c2c257836518b6024431b83c08123000c566801f0c3e34ec04881c9030609fc09840ef866209246448003159a2d0c19d8cf7097207fc07786130a9e0f063438cb086772d0c0018acd01c2007c01080370492322435f8cf1078233a4261833b06fa35b40f884708783128401086bf003a131401b8349061e0f041e6841f1a6e0c9c03083f0879b0084250803706920c3c1e689af011a0dd2010cb9b0c4e33dc0108cb081cf12bc22e4021849232240018acd03fe00845a1803d01ce394c31d86190c970d0c037462780062b34010824919122d0c01e862718b607c45778ce9098632c407383810c76186419b806e8c4f189c65840e5800603945664627894600742628003159a00841248c89168600f40fb80e715de33a4261868709e218ec198861900dd186e01a8b128c2f128c6b145bd82ba2ff22aec05f1aa1092600e84d10aba017c12481e6851700d4256828b03a5157631c8bfc89cb00cc18544e3868e1aba259c4af00720c42238c6ab18b50f96198806f0c3211c21e7c4b7067a008c24b83e482e7122423e8596821b0f3c077c01f007a385200ec17319ee33fc5af801d0c321a5c0868cff02e633dc259804509c9007631c8bfd00062b3400e803b0082010c6448ce915e60fac1a3869a803b04340018acd003a2bb400f804501de01ba22ec039061d0f9630d806e821b000c5668173068633da01fc3e507c2108a00ec17319ee000c566834302e633dc0868c5b092e33fc2598045007e00741e7c61909c500fe2de8ce900062b3401f804117fa32240bc8cf107d6387a00ec01d008a000c5868acc821b04340a2cb9b000605b4566410d806206fc00e85bd19d233fc0b98cf7096601140018acd08ba2d0c042805d0036043c5fe803f0c4201bc30c8697021a156c2708495079e3402086c003159a00c42de8ce9037e11745a1805d010a006c0878bfd007e0074022862100de184c313854f021a05cc67b8d8701ae15740c8823307a6117c0a28c89052e348a2aec05d00062b3406b832f0466135c5ad445d806200746588003159a00f467f817319ee12cc022855d0476039c03786170c32192c34b827709c2085c24a81cd0516340200ec17319ee33fc2ad801d08ba2c64310c00301f62b3222ec5bd19d233fc1bf8b43010a017400e839d81ae0bac6c3401d99fe16f46748003159a008c62d8021173600741bf8b43010a01746a281610c4100760b98cf7003a000c566802318b600845cd83cf1a02125406f85bd19d233fc25980450ab6138434a865f073a0e841b28d3d068e117467843cf895e0f3c1458311015207522dec0330b792d7e2ae8cb096b7117c6444b198af61daa58bc3c71aa92c36037887781f232c22dec003159a010c67f817319ee12cc022855b06f60f0c2de80fb0632124424a80210cda34045cd865f079e0e741b283108b7b000c5668cff02e633dc259804506f603ec6b643c38966156c1bd887682e72c3467488c119fe2c346748cb1008a05cc1e18c8882e705cc02d85bc962b00dc7334b0d82e601746a04621821e2ff2273c4bd1ba505ce6588cff00062b345a1823b01ce05cc6688b150a9e18845868c891bd22ff41bf84e6962b05cc6688b1500062b3465880e7007a0114309806f00062b344608ce915de2e6c35f834119e12c560018acd003a008c0108c5b17362c4e2518b11850a) (ReplayFast.packedGroup 6 0x38c0748a2a90f310fc43c4e01940a17944cb4c55875e108a331c43f0cc614c462a818a87bf111c2ce814107f60e9409f83de9bfb0a3425682909bc70a3c2548c5a8d8f1b1c2ec4de1805204ba6efc05100e9376626a85a89bab08246324dd394f2298c1048a7e9b8b0a243754d9b88821bac14485ce89df366c60f84ef151d366e6cd81ff041630126dec4e90af532266448d7f10d933fe67f89969b572a6463681f11851366e53281f314ed361618884b3006608a26bfc2b712e135162638d450b5135e6106821103ee31ca6bbcac7040a29d26b9cbcb0b722f1a05ac0b5045135c609380ab030d35b603a83f90052061a56ac6b50d7a0502515ca2b01e22b52071ca2b01c628726b4c05302a1356e09d8b029aa30ecc2114d4588fe13b24f0c53b13c1279629c89e49a8316e45a84d3980a2388a694c1d9056e29e2690c05302ad0a7e32a829e9a3b002c0ab40c780aa031a68dc0551bc9344e142822884630fec1184d0982720a72680c13f0b3a0a7a0a5c14b033133fe15f888c89bf0cc426f45b1899a16c209ac51d026933de290822a83bb112c0ee441f882e107a03cc05100f131660588c5890f3049c43c41e780be079a678c9f307f627ba674c591052133460908127003532c62c8829499130ad44b84c5d88f637f2159c1d90566317a62dc28f052200d40e847058e0a123a62cc43f031d3156090801a9897062c625818c989f00c433541e980b607a2626c05b1bc9312e01780b68b5f06340c5802f0b5d16b623f847b0b593126019831093ff00540ab471b80aa078a2a3c547091d15062a08543091d000e01780028d6303b44ff43c3866a0f0a2d1c1a30e350f3e16c85a2809b0134358438184160f3a023c0470701175622785d48b7f10a42df465185b619420ddc43b0375184e219861289c700dc2714bfd89522ff225ac4ab09691a8e01c86a2988f11042e54c4386ae398a34dc0630d35310601c81cc987f34f46fa82288283111c0a04c3d88aa18142354afd87ae2bf261dc52502692ff6018822703a90dbe1b4836f0845117e020845e896b00dc25a4b2780a6351a58dcbfd164e08440ff8b1a964f2c9c0fb8b1e97fb28a451581f9145d2eae51481ed144d2e865838b1b03e228aa5cdc13b027e20522cfc4a50b3d1c6e0cd81a70e352d86003832a96bf016406e4b5b8152149a05ac52101691c4e08e811b0e252d0e01884a9044e074258cc19b0e412c4e58687b98f7206943c34b0d835e066c40c4b0b800e0372579c05b01b92bbe391819b0e351b760cd86dc918b018c46249ff866a27fa576c337161521ae11c8d7109cd1536068854c8b47047443544fb89f6168a566c35909e1286626584ec942f122429743cf80860f3a342c4fb1afd1596241852e8673255c2f28958838f12642b28205096e0ce434281c69423132c0f349af9b361c940cd871c8bb710e46ad451b89ae018c2ed45118a22146c24749ab89fe108a49ccd1f005e1baa28cc1470296006a287c5190a1e123a461c48508f6165a460c53b0d8921e6056818e90ef11ec241852f0af505d641181a502e921ae214858b0b8635a41dc476589fa0d8a1dcc3a507f60ee20bac17512f5173622085cc8dd711040c546bb94de31440ff8c0e8d5f029c68f46ab8866114c2fc846a8d13029c0c4468788661a1a330c5df05f518fe227859d0d1118e602d81e2850318fc35d4245889e175a0bac823048a05d435581a3034e26ec3b188c7086a34b433482e303160a044d489c70cc2271416d842d0bc2170435a86bd0c7226ca343c6030b990a0621a85070a121a1c30189aa84330864140417582ea1aae411819b0f891a260a185d91a0a06520bac24510461a2421a818b02ea198630186610b9505d60ba89c08d1717f46f14175886a062c30282df08da382423582dd08861144208812b138e231c0c089c5120625944d989b912720b6c10a853b02e91a260d389ba8d0f140c28385090b9a1d9405389aa84830764120468188623822086c42f0219073e0e7867d895a12a42e74669814e3482328c50b085a170a320c42d0cd1089611282830ca2190233cc58b0be91996228846a8cc311ac23684510792104231fc67d077111c622584708b7f0b642c585be848b091441143df81ca0f7a31dc43108cd189e05086268c7311342384627812a006a20fc41f06e9188e253830e8c43342c2df461f85ee19942e0461d88420dd230ac0a90215184e22985f908d117d616c81bd0b7d130e21984c28b7b12ac18645bb89a20792277c1f118c9130e2ff824a893717fc23644718a6a175a22ec43501210fc622680c303290f361d383ee8783029468f4377814a061a1a2ce7106e90cee02880dc8497147c2e642458336069c125824485fb1484168c0a9045d092e4dd824b01221f12125c4350f8909261448594848b068c3b1423d899a17d20bac5b50b3a09ec0ba4235899a169a10dc4d3064d077629d85d683b716744fa41bd9a3a0a0a0ddc12b031505d633085d8828b10d40c541418b3a1752086c451080e11a2077c4cb03c9039634086c681c30d8c2114091814a0632041c035039901160308328804300ac0e8401d86a21a2a002c0591a11000e0ea80b10261000665880e100062b3400e80010102322402080450042316c011862100de186434b8005018a020c67b834d15e5020e25c84970ada)))) (q (q (ReplayFast.packedGroup 6 0x2da18ec31d0a7e30da36dc6df0db602fc37746df817a030436f470b8e0214d43854d4d8dfe2cee2f8870c853b09ec14e4a1b89921a62071c0e31cce286a4fbc4551285277e152871a93b7114c06d4399866a0e646b78e54800b0214017800492ab01741944943886211aa255c03311460c4425585ce89fb13f449fc08706c522d6195848306c5012619a8e4b00911ed63da8b3b06fa336a3dac37b06fe2cca189c3c706251d561e38d4c8e2b1c543aa81ad0f6922c6016830a915b22d449f88ad0a0a22c249fc50b0a0e24fa45ac943116a14244aa491b8052014c08781571b7204ca482c4b71b1124064808905123614d448f49058a7614e44fb490193be242c29b89da91ff241448088fe9c7b04440c54c65812e31926eac09f1c7935766ae8a3b02b629423c9c863057621c23c7c7930f1d36fe25486849657002c6df45c39656170c65b4c73814a08a235cc6b91baa080410281ed18e5375674e81ef1ba93a7e1ac807a850310a41d2811d050129fe10181ed040a29fa603cc07183207dc5334e9d98be07cc6474e9b81ba04222e0cc2918ae07e460b42458b82091274cc2c705f53a5e28e85cc9d2b0bec16e8dc5058d304e33483c118253a4e05281069d2307141328c189d1f18041254c138a561732344c43f0d1129ce6128c1303ee29ca310c2d50c413a3616c8d0b0b7d3a2e160829081e72a440798a229cf311441f64c7f840a07b463f450d8a1a3262652c45107dd11a621a84688d8f1264363485f88661144232450d994a0f745e1447588f6120c2954047808e11d42864793823a04643c9478f90be046c3c7464b807a03a43254d89892e13824e1c9c30fe516f62de83d0962308143f94aef9a7a02a435149c389ba20fa059c03901ce02cc0dd8c40936b10cc73c489b8152041a43ac59d113521ce11088ca8cbb04041fc404980920df472a43b9874a19741dc415982b221d443685e310e526c601a8b10920b241429c853b138524164da8537136121ae020855903ee21aa22ccd8908b22bba435c0fd10d524064828535120119fe213867e9ca7394c41d4e8987d60112743c47b0b4d357e2aa80da8d8f087c6af45a18956341a25fc3d7097e1682317c53b0c5e1b1a742c35f06e93a0e0f78c6c9d032a7473fc16514a139f60e282bd183138460088e109cf702a411648558a12215273cc6030b95341e21784071a0d39d613d8e309ce309b417b4ce98c0204d258ec4c9064d0a062df858b0501284602d8a108d630124358437980b20de2535ca6b19d12c560d8878c93ff0a3c58a828c9093212458e8b3b04722c92424c84913fe318a737c20f041a08045364e6b801e001c05c4e6989560c42733c0ed01c5286e07e80f71435228e1b988a29cc734c41f64e599cb22adc0fc8a7c865b11ec1964e5d802a002c05b4e5b822204ba651c1bf0455168e22085ce88b311642d1472799461c9a13cc23904f116a62d483f69ba334f41848d5509560a52297c4a51ba214ba24fc49f09460a3a72cc1f7042231fa72bc041047207dc13cc4bd04f1374e6e9830a9bfb128418747118b3a26422d1c5a308b236240d887109ba7049c0198186943b03ec07a80ff143933a660e8c6303e22a32651cd79194607e41078a78994735e453f81f5153d285e23f8a1699030a4414781bf19a129ae6408a7d03da29aa640c20303ee302a632c0a30035008625480208acb11ec2b24c49894e15ea451c4a7189107f645181fd18ca07cc1058dd283fb228c10981fd1ba5319653381ff180d228e4518c6503de081c6e94c6598e607c454f48a3985e30340fd8a6c9097212c45181f3041629f2451ca6b03fe302a425cc45156e07c463f47278e4e317c632821314ed1c9e3938a8f03fa2a22393c1ff03f6323a224c72708911cb602b81088893228c224872d1095228e451885704ce1cfa424c23b046e3202393c8490e4d27fe11f8ca28e6b121423d85908e5b094412a872e8e530afc15a872c880337f467443fd87fa10044f647278e4e1cd41328728909309ac12f826f10911cde00789fe8e4f094c12c87268893096c1288736887710ec04841438892050c0ca4e5383361f72121c251042a090a2e0cd150b8139466d98083030d393e21d818c9c9b034c2474d978952075250fc0f501f6287a06bc00901ad2d9e5b38b7d03e62d626cacd9508dd1a9e3338140848f1a9c1234d9585c2365215cc1431b2d073615c8996805736cc0e6802b143d170e11f8c6c837b06f42e14e49842a0b5c3064d0984f60ac468445c385b2170a722c4851bad38fe0048015026538ee375893902652806255859681a7005c00980d2853b0ac414e45478a8e25c22fac58b085204742fa45d9888e17624f0c9e11402249a4f0c9e1124238de29a890c93c314dc4f04e31827e365a500c9e5140138b608e8b809b2f16746cb81409c5708ac0e9c0310946074a711c20b191d3886251822c989b132c626459388f6164a354c0390d513866005801100e938564b88a050a8f16744f945458a8a151a68ece0b1a3a02da709c56b151d3846003812e9bc7378c2e74e0b801e001c05b4e059c0200ac1464e03863e0d6a2ebc37f0bad2b7e2f288dc8447324460c822315bd38061468dfd03a1350e0288d868bb316742ec4529893a13b42418528886f10dc6a140d7800e035a6e2cdc5188d28ae7008a0281c7) (q (ReplayFast.packedGroup 6 0x9ec33c45118bce17844de400d97a22f741eb8bd2800b0034002450f801a3752247c00d18c9122e0068cd0890f00342a24481801a198a1e5c00d0a810de6006851885f300342874217801a1442094c00d025107060068626837f00341bc41ab801a38a20d0c00d091d006e006801a8097012c6f640d380721a4a006c00d01a606841738a3e8343003406982c8801b121c24081c10dd206fc35c84f1001a13b42bb81a106ae147a0d0c6e9037e0afc37f822b1695034e17c800c816b10d4233400d81a602d400640d3801a034c5a586ff0342085c36d41a1834200340698b4b0356174424d870a83570684006870f05de184c37181ab0e0d068600680d316961ba40d083cb038206fc35c82c905d215fc2458487091b0b942a943cb890e120456642178dd209942cb41a1801a034c37487eb03420afc28f41a1801a034c5a582cb05920b9c6e2853e802f080c543401383ee29d2006c1a107960b8c369801707962d2c3748e830916121c24081c1002612340df82df001a02941708d6d1c9a1b4400ccbab03ee080c582400d87962d2c17181a1002e085c16f854b0916121c240846d05ba0b1c006840d09e21e42006c481001a006424687028a971ba42a585c104b60974367421785f60f2a00bc3cb16961ba4171848b090e07040068013037e005c277807505be1e442a5401787961ba424584870902070424681bf05be085c17080171c9a1b445d040178796085c17082df0026005c74d421783420f2c171800d002601ec1ac8c3083430f2c5a58ca3042e3a0c37481c1001a004c0df8597034236ac03a854b02021b542b885c28df707d41008a6288cb10d470443cb87961ba42cb82650dfd0f2e3748487038206fc1e586fb034237e46d543cb87961ba41648487090207040df82e90e121c321e5c3cb0dd22dec0e086e9037e1ae424384810df61c24232800d00321c14099470d834236ac38684f087971b6c37481c1037e0f2c35c870908d30ba416443cb8db611a458486e9090e12040df84f1152a0d6414a86ff0796147a584c1bf152a2b9e14982ca88d31b6c37d87090dfe114c2348e54952b121c240848d0df61c2423285908db71ba40e081bf1b562b9c0d046d18db61b4251fc6ff034a1b8a482c0a702151c0e09787028fd72d2c37f47918aa615fa3bec42f08211cde22a8dae8d771aec39b8c8303e22afa39bc20b03e62a02386c35908d91c2e37f8c450e0d1c2638686fe8e0b1204009848d002e16446408cb08e07164472547019afa108a37ec0c30ed91bee6a68b3b0df9147e0e081bf180e147c51f46f99a46398a2e2c40b1b6d167e2e2859e85130a2416346f7831a04ba37ac4af13610cf619e8904882b10b41ae841488cb114c21784f109da10342fd84648de7066420b818c8d270a1c34946f1878e228a376c00b000e055a372c6e50efa06bc3f546e5833606943c846e1856239d236ec0290d411b5e2f4847089fb113c0ca436d86da13f2366c5171611128e2518a188a4b1cdc68e428b8376374a116c28b04590b4629282d08b2f1b3437686d5037e08a42cb80a50dfe06d436845978b2e1b5616f86f48d9b1bb436b86cd0daa1bfa36bc1bf18e6165c36ac1bf0daa31cc1708c0a8dab03fc36846cd84be1b422e0c6f70de6178437c45979caa1bfa2a5c48b090206fc1148b5b19450ae613d82b8816b02d437441a1838217040d08c6d03e632aa0d0c1ed040a321a05ac1a1016a122c2408a950a960f04334852b1b360b2a2a5ca9503420b24173853f9b121b7436a451f838206fc125cc0703da080c53c41a1890e12040e081bf0496068427682f90d710686125860305c202d45a583c10341092e1708c0b016a122c2408c12816b1b4405a86ff0a7e037c36640d38a3e328a05ac0df002e034c12580b51695092e3008ce90882092c62540d38a7e0b840db80df05be034c245848705c6152c240848d0de21b843828709017a098c29b8b288a7f06d429f86030dfd14fe36b8c4701be12042468ea10a7e1bfc17082dd05f60b7c1718dc50b2e043437287010e161bec37187030dea030431f46e583461b92750cd1f0dad3a761dd8d7c9d0706fc1148b4a8daf3a0c371819d0dad3a0e17086ff03661b5a29fc5ff0a7d399e53d81f3155932c6240800d003212340df812f19611c36386870e9b13362436b404986fa012272ac1af0dad392e0df82929b13067c371470d8bca1c3264bc4311b1531ae205846c8d9b06d40dc86cc8beb09ec2fa4c458bd61c3a59dcb3b0e0d063e220818e96970b745a582df05c2004c00c8151188a070437486e30dea076409c8bb4988b1bd437682510dd1302e60586e2986311b4369c70d0da61c1a605c19b0dad2dee0e081bf18523a0c64b4b4b85ba1bea373c53b018618fa36cc3bb0d591b4e2f1870e83431b4c36c81a10dcd2b9e2438df8953b11542354a95837e070435c8487090213b2539c1f914d928ee5398a3b18d607c454a4a85981607e462245c1838206fc2e0421d9862324410e8ae694ab301c51fca8903e2317a51dc20303da2a12519ca3302e205e40bd8a3a946728cc54e816f147d28ce0bb816d16f51bbe3778a3302c205b45a54a338dde28fc0ad8a548ddf05c40bc816514651b7e0bb816117a502d600681bf002e02d465146678cce07721a2c43106890a762ce829c8a7f003400b84c3026a) (ReplayFast.packedGroup 6 0xe140d881b70cd22c520dbc1b1036d253629b882e83d7349c0f54241842a094412049218216222e36581069013154c26285808677041c19d810a8e0706c43814593890a164a3b7c80912811cee16d88b288371ae43468726837314ec20d41b1837206c439d82e10edd21b62ce87b08edf0e1433487be8ea714e44c3467d8b3a1d4a32ccdf313d5009e0138da687ab09ec72483d48c9f029c083464d83fe2c12306cadf11b517de550816d16fd176602c8d4b16bd151e01b830c888f0024585444180e601c400d43f5821e3602072c23101ca17621e0c3c1159a248412c888a878323dc4ca825d10d9073e0e783f5078211021fac9970cfa0f040e742838146042a118c4470461073e14183f5039e1804384844087eb265c1fa82830bee18343268c890cfa176c4f785d10ede16ac2a389f3081e37141fd8cca8c9b0b9c1fa460d87ea0bbc50245f787ea0a0c0e785df0bee06bc50282e70fba25c40c781bb13e60f7c4f7443d98aa123a141c8d90c1a073c21e828308830b8472942838c020b84171844103160b7c62382fb022e16241578a05129a0b5c13d82830c9a248c2da82150cb2060441d460d95aa25c210cc2d70c9e086430643f587ea265a56ac2dd087b265c21e867c93cb0994129885a887b0b2c67f803511b22534748888c87eb069441d41cf93fa2cec1708e53039e19a41fa426984d205dc0b18a5a84d32a8c0b08bd8839f2cec16f88d916762b5421e81cf05c6036c4a689e504d2223256acad5139d09a61348ae293cb2d6c4f2892696b714dc71b4b3b932e2cec33e41cd839a253259dc6691676273a5a5c2b50d4d2cee56a89fc8cfb06bc3ee4035888219f401a4b09838a219a571c1c518452b561c389e287e70fcc27941cd839a2232566c27104c2216a542c4330c0611aa539c42d0489266e04280dc9183085412988c093072b543204631817604222c6c42f07a11056318841485f3163417c493b831604844c14103831e040a396c32b1b761cb23e4c2e505911eb649d87ad023a1f2249dc119023624ea1fac1bb07e910e621c858f1bc5203e09f813b101d08c609f859d0461040e05282e702050a36160828c8e3f04fc09d871e820735c40488187082e04843748199164e040a388c71112bd260e287818c9083315471d47e18ff6142c42045438a861f82499c0cd01a2006a404c9570c8222ca3c9c793057a2b8a403ce4f1b3a143a0dbc1b70e491c0e0d38806870b0e141708702848707641214385870a069c415480198aa006a1c2c70305c2069c1c247ff814a0bec68981868a13141428487fe83d707ac1f647e189d215fa3d2c7cd0f4a14ec3f045b3900214d440444158b66105200cc01917410a061fd8280867b082c19e45e38bc6266a196c34b06591b3e1a586ce8cbb014432e429d827e0a721c2c38510611c0e0dc8985070a25fa37fc11b12651bce16a8702831f115c37f818f013e024c37483790331063e37f89830de60de4374818e9307049c0c3476f88ae17342208d1f12720db42a587048ed70db454247418ed61d0429b876e883714dc4c1418f8836063201ac1d5006a00c40c74a638e4a1bf637e8746941b082c61447ed805a0c422f3cd3d187e08aa2bcc2110406315a0f2c1e50b76132c2bc45c793ce24a429d8a0a8a2b179c48880bf100d0fce1f984ec899b345c2668dd681c3171c28a80e0818303043f649a784e6096c494499f893a38821f9c31f098e0fca2d4c35b0942358a27ac47f09e90f3623f847b0b5101de016807700a6015c1e641eb83d60fba309c613183a318c0f98ca08be738ac11745f186b617b60168e68882711ec20945eb80d213bc53f8a7314c5179e06080bd1061047e08f87a68bc7178c2f985eb0be228322f1c5ed0bc6179c4cf45ed934217b44d3485d805a0d6a13ac2590e91097e13a825f04de21724e4c9c910891d2e0168e428e271c4c38c81190e952a561ad84a106212a1e02c8d2e950b05cc2d14a3f89fe02241b145c1947e17044af4a3f8b8228fa53ac14f0292006a51fc2bb126128ae49b89a30b1626322e4c4190b91148e3b887790b161d3228bc5230a2e068220dc41b011527b600a83af01c1272641a858b10191cee17081b703721d722fac2b10be91cae39d82590e55091e29d824703b9005e00b8c16858f0b7416349bd8022001c09946c3879615f214fc29f0d85252e4de894a8d8b14dc36245bf9a2a16fa4dec58b13d9243e2828507119123fe4b7813910711fae0d787d88e1b1c340da87728f230b24694470d8ee61c340d188388e1f13946aa8dc28e1b0b844c8470b88823a3a384cdc505f51c1e2188c3c89d713ac2c040ad813602b400d470588ae1ba40cc818d01260de2381c64104a6342a37fc3af028e048408a46f38de61ba606780cb00351b8e0948dfe87eb1104255818f006e12d418884a70b450cb602b832d07e91b6e3018c3a8dab17f423646d388a218ea344c3c70d111b46193832908f6001c18646cf805a015c03b46798866181a331c455086a11aa313c627018202f44174627921e02fc40245c39456170c2f885eb141d170e51585c31345184e63f8a848b87178c4d245c185620ad449b45978866173a2b8c94d13de162c50142d385a639c22a5ce3d084515160fb82031829150617588fe8a7f1bb46e4451f87b60f5c5e845118a2226fc2f689c88a33))) (q (ReplayFast.packedGroup 6 0x279c50586e712511a9e35386c9834a20fa362c953023a1f4a353c2e713fa1b1435389750fbe04fc15a87770d560bac179845d07a616ac49489f11416237c0dd85b50b3a254c1628a1507a91b1635382f30fbe27c417381bb12ea0bbc4a98a0b0bde1b82353c6a705de282a353c5d105d60b9c4ba85c701c9196621985ca8c23073c501460b915e237446a86e11171178e659856319550bde2f1860b05ed0f06287810a85ef0f0465b42cd8a6e196214cc71111ca264a130c38b072225f2123c2ef0baa0b4c450826105ce271c2f4824712ca0ad44dc86a7059a38c2123c5d5053210cc123814705ee0b3c45045418d7a07744d942f792721c12167c1af0f890a662ea82e10aaa181c4fb87a6848f271c4d9838713521754169845505ce22844d98841113e06642aa85411aae0b844fb860701761b5c22582470d9223043628611059e0bdc5e482d1053222da450c2e112f5227e2ea82e105a609844bd467988da19e4233461f8a0e0b6c13682b50c3d21062f489c6905b15a465a47a793660e1c4d4479d86aa042a169c2e105a61e8c175879d12051e8e22a85988f3b0bac1c5891085a70b4c17589188ed706bc3d842d385a620b417587a685a720b43ce82ef0f460b9c1da82eb0aaa11740c7876b0bde0b4c15a82bb11c10b4e42088f311da0b4c4504841908217d447488e305a6227a420c92d12260b4c455476b831e10d422a86af1c76210468f876b13d91e8e175891f0bd206bc3d1845d114a23ac169890a91d70ad417388ee8f3b1e7417589108f3b0bbc1c3879c8f4f06bc3d3479d905a0bac173879d121219a40d787a88f3b14d407281af11d619a43ce482d85d623ea414c4510c0a250a3fac2e11075142628487f50a0e20b23f0c7e11051204e09d813f102506f6158827b0b1606f2492cb7302da2a42478c92511e217d43814b5b8b562a9a54bca9702c22f322fbc5f702ee05bc5214b3d86fa0e6a59dc4a1094e160239ac7351b8d23de47b81d912b5210e2b485610ada33d2226cc0d03ee29b2222c2d50c3d10ae0738e7a884f0d5c6b243b988a63664233417f8b961624332899d13e2279c17182e1084e05fc215811b033620dc4148843088a0d742da83b8884f0b8c1708427106e210c16f82dd036e0394409442785c6282c22681810b6a2cec4e987df084e0d740a2811707712cee38487d6834f069c72949e1834e27821e0c1a7078127960d389e4839f069c0e74571834e15c21ccc1a7073101260d38048962b069c6bf46b1834e1ac2453c1a7114d200e0d38802924b069c492439b834e0e6a4e7c1a7139d0e8e0d383a28743069c1d04405834e1012478c1a711e124be0d3892e92c7069c4b1495b834e256a4b9c1a712e525ae0d3896a9313069c4c44915834e245246ac1a711a926de0d389b68f13069c3c44827834e209a408c1a71021202e0d3880a8e47069c3914999834e26624bcc1a712f122be0d388ae927b069c49e4949834e252249ac1a71269253e0d3894e92a3069c4a848b9834e22e23fcc1a70ff122ee0d388ba910f069c4434861834e218242dc1a710b5213e0d3884e90cf069c433488f834e223a3e1c1a70f8522460d388909103069c440487b834e21ea1cfc1a7073d24360d3890c91ef069c47b49fd834e27f24f1c1a713c520f60d3883c93a3069c4e84a07834e281a493c1a7124d23760d388dc937f069c4df4761834e1d82586cb8f16d207cc5ae4adf998607cc6384937926e2b7c4ab43b7985a0edc61547c787220e2c3e34b0b835e066c5868817070e206a584c7bd034a1e2a3dfc1af0e391d6e3df81af0eb51efe3df81a50f192c163c18adc95c710342594add8eba26ee0d287248efb114c236877d08d526960d6875c8fbb1efc3adc19b10391b4e20586d28e531ca415b874e84bb097412c875a8443069c3ee421d843a087c1108adc91b7017422d460d870e2512238c1a70c19064e5f6819316790b4e23886c90c220b4a469c1a7115e236c74688d2839b069c0e645d5834e26ea2dfc5bf0ba925c60d389709033205c1c488188bdf2b8c4d285ef0bca282a4d2c99d0bc22692571ca09141e17a44d14983834e219c448898310f522360d3888c91b3069c46c483b834e20ea56fc5ef12a516be2d78e6c959b069c5664923834e248a56ac1a71c292b3658488b88eeb069c3ba4a058bfe3a5a4cbc1a7132d280e0d38a0291eb069c50241b9837223d2531c59d102923d647c853511e92836088813293e714545314245830209124f7c21706e90a7e14f87d88cfb19f43bd49c380a6054a0c4c5df1d31020e6d9808303111bfe2d986fe91cb23944d2480583ee30222d9c119023a1eea0dbc1b70b6620123a9c1b90ea5265623d847d1b4905062ce81408a3310a428c48e587a61c421fec3fd19e11c0e38188e490db0274730454185de1502346cdb30d1a042a2d9c1b70b65208e4e188228e8b00cc085453b8e8214ec29a8744853f21b43f24141853e05024c3c08b130d09ae137826b10a503361dd836e811703341b080970115261e220810902160344247494d82761c92419cc8b1516084c64d46c386a613ca30ec33719ad15e620c861c8a87150c2bc8d768a8732ac5068a9889d7150c10b84eb0d85105602a8074870b122c0c34245882a0fc20d8c5070489069e0d381b0836f06dc29d8539108506de4a688328363) (q (ReplayFast.packedGroup 6 0x155c549816d16e91c263ef81af13391bae2ad8c928dab15842b68ccc8a0f073c283443390aa10cc28346c1894e359a18ac31502e9195e21389050621187e5c0816d154916862d083288c3b0fec4c6460d8cfa1dca2eac5950f1e21345c045a188b636f41974571853e06cc14c45418ef21dec2f2875c8a7f22bc45044738d4627fa09ac5ff026901b6036817486b70d6c23981748a23018422d45079b2a1dd2123c5210b0105d628389c702ea091c4bd417585c205d2283c2ef02e90b3e22985fd1285091e12389a90a2206bc33487c4848f0b3c2ea851102ea091c4e08737138a0bac481850708ba231c32085410d6914460da87628a0f17542e885df11f610cc54e8174890304ec09c8864826f2be45e886b117a9017e152805f026e379222bc8fd0e390f062b68cf882a30c342d0830a826f120409b8de9054a017c70184d709aa11cc0a8845707da1064170814708ae119c4bc81b5035e1d841e087c282a3054408983ed08a21752240c2a513be0e1616f82c883af00542408e5d070904de70e8de9054a075c09b82af0a7e15c41ad85070c1a18744db8963137e05042888d95039e1d8230ec60d0a0e187417084550aaa19e230ecde90ae20d6c29f81748c1b141c6f4857106b614fc2ea8175048e38cc36a87148a0f0a946f4857106b614fc0eb81370baa11b415785068ae30a944ef82eb02a914fe6f482a5066214fc23945078bbe27042ea89b912ca17ec0a089c6888713bc44643398bfe217a122c19d139105f60be8947048a18720bec17d0a0e15c42328339145609164a2861f02fa177c283894712ae15c421a82e105be11ac33289c911ce110c4a583a50e1204ec122894082fb141c4ab857102fa181430689c90cae0514696843505be26f471f802f0cca251447380dd1b3e252c0618d5a8caf1ebc428860d85c205f6306817d0e9918362b885070f720bac47386570f5e119422e894512b2077436086b70cd21dba283c60d0a0e1d3417081a31391141e30682e11392254c4ab85710dd60b8c22e866912b21cec2f085068dd7183430fc2e10dd62722306ca2b0c1a06944e4460d926e28ac4a98957128e10a4385860d1282340c459861f05ce24c2306c60d12a51c2e32b87ae8e1315c438389c90346148c33486eb83361eba32bc1af1455187651586570b16187232bc1af0f5d18760d787e28c13254c504858b13e1180622e878c8b6f23b44cb43fd85ae16dc0c781bb07fa103c177860915aa16ac2e18cf288b30b5416d88ba85af11bc3ba42b383b2089212acacd125d023e50188ef011e11ba112c2310cae340210ac23304b2078c159414b88ae033c0a5408f93fa1804501861d13fa073c3ba870908b20b7c67481ad05c21fe43c4880b1022209c401821504aa023c16b85cd188e1bac13d82b10a06162408b82248e131c8c0d6870888b3073c38582e108b11c2617087090f111c8e0e782e10e45187630881a30ee918063008a0288e7227c30e84731555076e50581db12e920b6000855710592136426889882330464459490982c205b45a448ad9392066c44bcdb10fc522565a88161148d22165a681611485220e23f8e8690fb032460f4877826228ca2c2c5930b0916fe3f88897110616fc44a4863994e155c65447fb92a61fc40e287fa90ab10cc0e740178336211a009c0171b5607b4009485183362722426c8850b16218a39dc2d90e75141e2db8945115a250429a8a7284472cac03d421d843a088a282c8510a0a215443e45058a0e1414426485193a621442858894907b0bdc41e44c9899221da479c90906191eae0b6816116a91bfe525815b14c116ce3bb88f30eb9047637f85b30f55046608c811d0fa9242601b8d068d8b254c08c86c491fb06bc4d247cb8ece06b43e548fb938a17944e348f38bd21dea0bec1b5145505ae5c6816d156505a62ca81310e26148c5c0416782d22f8465c8167155505a60b58bd102d22a6a0b5c16b02fa294a2fac935133226242fa895a91e323c448a48ef839e1dd200bc01718d923b60d7822085ef0b840e7855505de0bac4f080db05ed205e40b81f1177605745b54817975a05745b1464d82620b2c5be44ff857e26720f9c1f3145e2c7c0f88b0e83e713fc51481f3144d13fe105864c83ff07fc63e81f1187107fe10581ff18110dd627f837488e7227c19a8ab6807b00f41be8473102d227e30e833f06662ab230ec3430682187240bc33716791ee64e481a514551e1644f8785035e205a3dbcb0b16121ee41c38785034a1eda388c15b17e506e638881b9134122de37288b711da296c0b28aba91db05840bc8ba903e2082c5dc8be911d7128450c48b7836e069438888b689f313e40bd816317d513e6663816517b10f461e884f90b2d23a620c89ac91cb23940b8816f15be30b2472cb0d02f62d9a471c2cb11c12286450887091c31e4c6ae48419082212a1fac3c707e9237e6dc85c5061d147e28f8cc091ab0f5c1ec8bf491830afc3ee48b7916e1ef245ccb09116f06bc0cd881a914b229414c48af857e0adc4af48ab95c634f244fc1a5113d22960d7829e91430afc15a8868913f066c3db484182e205e451b8a4103e628d23e9c9110a6a24aa3d3c7d91322067c41c471183721d4c47e47058dd239b236bc1a513390a2e0cd86d713fa1f7c4fa84350b8a0a2a36bc1a5133a0b7416f897505c6) (ReplayFast.packedGroup 6 0x70c1e184ef0c1e04142058e1c8787103c532860f020a102c1f28c050786306c70f844382c22e8a1e1c5e715b60f94602840f14ca183c082840d0386307c02188a31842124c1e184428bcf0f94602840f14ca183c1a38c1b15da110e0408c2287cb103c532860f0386307c020844315b603c400f83e48887183c221845f868e306a221c40f0386299460f84b90812183c082840d1146308424984050d22153c22f8deb04660a5c16485e705c20362207c3550c1d10263078355183205dc53240c98192308c1bd8398820b183c1aa83471836070c60f840f0812191408281c30102110a082ca65160e03a43ba8049020a158c4518c208c8b183c1aa8a65068e306c02181c3183e12dc1e9831b0cda197c20480c9184627f41bd857b0742228c0788ada881f183c1aa8a65081e0f1c0b68b568c1f183c0e18c1f067e2992316c04b05361a3a307c1c3183e0cd46bd8c1a838718b4532835903860d7401684070d9609f20e1c62d14ca37ec602802d06b2183c60d81c300f613140288c23049e2c1c6da823f12190e6e6b7839a8c5f197c03483a08c5b183c60d8353066d18ae003830e8c1f1a945d1862514ca057435f8b568bcf2994084810b02da05845ab80051745176e73289550211147e561833719c108ee0cd87cc846f147c2ed823b046e2eea2edcaf504722bfa28fcbb5179208fc57b400d801a147c65c83dd1995147e1ec851e8b7b16f45f781611579173e53584ef02f2059453f8a4c8b7b05e40b28a5e8b6b20e40cd87d88a0f35cc5e7433988160ce2270c983110d13760e7883d011d126e4cb81a5107512660ba846f88de1dda0bac82302ea06743ef4175904605d40ce879688df05d439942b9945627240d4852284df10bc2de42639342263c4a9881b0572257212dc46f04c61cbc12d873e84c709bc131885688df21bc13787768663307410c8333183e189460d406f866201ba202c33109c10e6e198839a87470cc41d143a186620e821ffc33108090c6e198831a86330cc418c431786620c5a0bac4dd02e90e4e1c98174871b0e340ba438b871605d21c1c38302e90e5e1cb817486830d040ba434387fe05d219bc33702e90cd619a817486670ccc0ba433f868605d210cc33f02e9050e10c8142889f1bac2f344279c8e21f20ebc01103ad100e3fa846e87e31eac37f403d866e00f212ec5550ea5096e12d825c804f040401343d59b5e073a1d2c49b039d04d609a850686bb128421342f78cb2141a169c2d305ed0ade39b81ce856710cc2e742b193ca229c12c884e853b111c050812e851332442b18c8e84f7100c0ba427781f6360a120c7bd033a206a118c50d07b20f5c5e6421991aa2fa41ee8cee808f087c24c823704ee1924323869d0a9e011a0c0cbc10a1a0f6c64f414397c6335c1ed8ce2825710c421184551ad503061448776817b02f406087e8817b02f405f88588187050c1718435028a024416f8669052e16ac22785b505c2055409c8181022e030c120829d120e22a4488835d043204ac48c8231074a19fa10cc1390302239c13d8d090562194c10c8bcc853b16d409c81810dce234414e894505620f5214ec12b13b221fc15b82b28483113c48e89dd0c5e0fc2061c59d11ae24744ee83f1018618b432282411111050e16f814303461bf20a1c143053901ae0358174853b068c171877a82871c340a1862b0c1e195414e8231034605143a6812b0ee1142628487e08b9715ec3bb8537908614dc431453b9b32237a29bc55b0ac632b2031c4d700c6114419742d1800a28ca166c0ed144909ce3ae82bb0e9909be1378272851314ec3a085390e9109ce139825b11f1098612c8271122d088e029822282a7014c69082e702a508a6499824e82ff14dc3e84095812a05e40b28a5a812b2fac0b08aba80ff073c04a807f05a205fc22e82cd081a09840ba41c183821ba40834095839e01fc30183d10bb60b1a03fc09510aa073c2e582e10c0626d454283d108da199403f841d05ba1044114815500e2070414481148b97172c166c1cf10aa362c16647638016004403d45cb85a2073c26180950d5605fc2e5840b02ea1174130c261035e1f1a2e5c45d08220d642e580db0f121d6c36487630dd51e2606d87b70d92179c3b1c2e70a7d1b2617382c88bcf33342b08c8e8b970bac3ad417f85a2172c0e7845d098621542f388b905e6180c1e8817f058d179e17087088b970b440e785cb081a179a044c089020d172e42a81cf0986172c3018d8b0955172e0e7809510aa172c6e6846c8b8f230c195458f86ae13ca255c6c913390b360e7845d08da180c3ad41258b8e0b343e940e1836e04ec48040a1802a004406e4095814202541e281248143028407083d1839e180c17d41258216215405484aa81c3073c42a8d8b08ba130c08580a90f6d028608588550b1e343c25580a1012a073c4da810911d20f44070893305ca049416240e18212163c04a8d0f014221540e788e907a200142e782271b16172c4da81cf098617e406d845d116d025642a85cf0b96343c0e784610216025425583bb01c1163e42a858f078a1854255810a8b1f215408580a90956163c3b182ca8edf01843774763839e180c23647618c3a264239dcbc30ac22faa2f4c81d0bd2211a1c8c39102e91bae2b686ea8e472a4c0f88c688e3b0d64279471592a60aec4ce470b924a))))) (q (q (q (ReplayFast.packedGroup 6 0x2640a08051086a0b840c682e70316312c7058e5d0586055c71f84070205050621a85ae8207040c64681791511040e0bb817b1519014602880530dba0fe46e140519cda01446b640ab813210d41738d2d031602ac32e891b1cd902ae170809905ce0b0c21a818b1a5a042400280ab151205845df40ab82ee058c52740a5814a05dc0b78a38814b2a240b68b6c81330bbc04880a5015619a417581cf05c2026450388dd1122249c4e882bf0b861bca04cc0ab0122029433482e1039e0bac04c88070206280c17082e707f9040e1588e51039a0134081814108e2234a0a0c1c5127a1c0c207894e820721ec427888f10b6056437940998cd20bac158819105de0b9c0a584dd05c211641fe8e510586026446e88911cfa254204cc04d04aa17945a5860b09c239f44a4409181320244055c2e105ad0296170899681230b8421d8377039e024408b8425020607341738611014a218443388810a320bbc0ac40a582060bac05281cf06ee10ec170861105de26f40f182c3039a045c0558141042a262449a88f70b160b640de8c770a0608b210ac5e5042a249a0a0c95b0bca25ca055c2c30bea23c412c82150c4224bc2c5896a8133117417380ab05c2050439480991a5a10d40c582ef08aa13041648a8902f201b4646840b0b56183464a4141815602640348d2d086a062c22e82e108aa130417382c90a7e2a22055c0ab036a0b8443840ab88ba1cca04cc45d01fe1ccc17382e101fe0bbc175845d015602643a782590e7902ae13a875e8133117417080ff05de0bac04c82f504b6130c2a0409988ba0b9c17080ff0e520bac04c870d027e05040ec85830e7d026622e82e705c203fc6968455086a062c260809901560bac1bc8e6d0c72156412c87468ab303fc394873f0ab21e422c1c6e107be1cac0dd87428ab310d40b0806d03ee17140a0870c8a8f096c13887768a570b8416444c18cba1b740cc44bd8de20d6a21ec4311c4d0dc61b8843c894b008c101806e89130e5c1c989d288cb0b8417785970c0d0f4626085830c590b562ac84f7047212f429e42b7949e056c51c425788f61cb2061c4350122030c2aa866904a60adc12b88cd070e232215bc435031602443018687136a0f44252852b091237dc2364257818619a42aa85d5086a024429682b701b624044fc890f195a095c48e42b785be094e4c880c30aaa10d41798253014e1abc0858dad0d120d542084253939a030c1c389dc818727d42ea843504a626444fd8c3d10720b74061896e84a7094c15f888884a70adc4fc89f508ca151c21a809111ae0bac48e89dd04a60b5215bc9f5056e151a2f3c4a10cad175617782e30b7f151c4c8446588ca27ea2a3c1a510710c162a38da908f60c14007832a8b5b0694418455d94820cd451e44df90de06943f844bf82c22fc225ac43512750b5616a85e50ccd11de23b8ab8892738443b74477866e336220bc4171345067e0cf879888bf114469186f91949110e4e989e90a16233a0cfc7fd033e22fa213c11d026228ac5c0441792fe142c45f4105820a2222207c5e50de510260d787e488072b440b0816d18022e747088d46860b11f4182836287ff22140b6815b14b10f9645884e50f5a0e4c085871287af20d40cd81a50f750f0e0cd881e87831394458810a85a3040416843b582de05c40ad8bd28663105c20c8d9107d9077668281dc85f3148430280a9083e250a17bc5d902110aa62b483c084d70dec1be8b3080bf12ec1bd856100bd099e135887104ce22fa14bc1310ba9097e1a183151555090607681e983d209041ed83dd1665090657e8afa83d32cdc59f83d91601077e36c8dfc838716fc4a941a9835208641998b3483532ccc19a8b3881d309040d480e883670be417b415f81be097c12d410590ea21a2074c1b30f15032619983411515017e0e18318809b01340f48a64809b03a460e8331020a0d5c1a58c1f183612dc1e183d7052e03240268ba300be0aa46028c27009e0c6c33786830cee0ffc25f83b50b0617b4612404d81920cc41a58c1b06ae307c25b810501d23074026815f0cde19c45ab86830d2e12d41ff8c25076a12543f684df094e158c61040c986ca0f941eb829707860cc41a58c1b06ae307c25b802d020a03a402f82a9180a309c027831b019219b433786730cbe19dc31e847703be100c2e882331abd0f5e0748c1d07ae2082201c3a301be1a821ebc3c307ae0f940298d2f05c20b121f2c0e9104a30721ebc0e9183a20941e183310696306c1ab8c1f096e00b408280e9183a014c02f8b271a5e043c602804f063619bc34183ff076a36040c78074878703a460e817b18310e760288085073904161e9827d020a0cc403980e9183a0d2c60d83d9174606fc410410587ca2e8c19883c318320f4c0748c1d069600b460d83d7020a309c0aa85ab0b5a06441dc84030ee90f9619880e9183a0f641a58c1a878703a40bd8c1c820b03a460e83d707b20414613433181d20cc21d0c451086d07a607481791839070e6b783a0820b0aa45d140e9838610242078a6501d2109c08284ef09a215742214105881e29943078105081a070c60f80e90ac63084451810b01f61cca074c40f14ca183c0e18c1f03d22c1c074804908bd07a60f483e5183507a60e18c1f081e0f0c2778081081207a469a8c2314ca183c021837b063218bc33643e5881e) (q (ReplayFast.packedGroup 6 0x16ac5cd88150b3a2f92313c2dd0b5b043421a840d0c4e0f242d683830fba10d4344897e8c5b0a3c03d8df9001e120c19d8df5073518a63d383151625189e21a83c9034a06bc418878d07061a2441545ad8b5a2612129c2530f4d088e16f85d9044604221e4c44b086a10c4217841082e70f240b98595026238fc21985cd08c224e41b181d887570eac208462182da056c52e436d833606dc41a882302362e52044c36d01121d92308cb1307061e120ccc1991609183e1a187b48ae3354c18488b1061611ec5b0835a80ef114403b44718ae218321f6c451084a16ec23884f507d9182e2a688b08c0b189c3bb4499960a126c24c46038ada15a4675460198ce07c454841dd83ba080c0f68a80803327cc00c438b87160e343bb45ff87fa344218cc449063117f62fe8219066a336a2fecced0666337a21ec07f1c01023e21e808e88bf117c047446588ca023a2fdcd25011d094e129808e8187030c04744b5896a023a0dec1bd011d0ce619c808e8bf33294047426f84de023a1d0c3a1011d17d636d808e85f30be4047406380c6023a2f6c6d3011d1796414808e825704ac047458d8b1a023a167c2cf011d05460a8808e8bc723cc04745d79156023a2eac665011d02d605a808e8b8b1c1404745c398d6023a2ddc8e9011d0ee61dc808e8b6f1e8c04745af8cf2023a2ccc77d011d165e64b808e8b17281404745898e1e023a2c3ca85011d160e383808e8ab3198c047454d8c76023a2a5c5c5011d0d161a2808e8a77276c047452f93ee023a292c943011d1476683808e8a3326d404745038c6a023a27ec687011d13e6345808e8987130c04744e19a5a023a26ec681011d0436086808e899336b4047445d88ba023a260ce6d011d126e71c808e8913370c04744759c66023a239cdb9011d11c66cc808e88db362c047446b9b5e023a233c599011d1146228808e88c311840474407880e023a206c40d011d102e205808e885f10bc04744638bfe023a22cc5fb011d114e229808e88ab17e4047444b88aa023a221c605011d10fe301808e887717f4047443588da023a218c46b011d1096233808e8827118c047440f886a023a1fec431011d0fe604786010ff90f3e23a807f08250e4646d810886ef1e4c165844e85530aa42f14375811e1344218868506ea06820ebc08f14ea075a161c56115a50aae1bd84bb04a9094604784510216028c08485550a760dcc1b5847b08fa14dc2a68370819b0334311424b80360de408a42439cf2023a120ca0f0b3a25da11bc6ab011d07be44b817c83b3108c1558a0c839f25345ed41a780ae116a0cac2410ada1dda0a2c145011d062624481cf0ecd040e0bc8e80811f040c0d38d950eea19a44f1808f13fa0e1c4e741878ab632da077c187009a03bc52a41878496083437d40ef83de081c53b40bb821602a4627408f8176177c6ca87750586062404787ff06ed023e446839111b20b0c4b880ef162a023c16f89230b7607641288c5e811f15541c8808f11b236543ba82c312e203bc299818705be248c12186430d6e0ddc3288669139d061e05d88d90bbe06240ca8285030e08865a18c4f0b0106562c48391017625c4081883b1b2a1dd41618189027203bc11b819504420b7c14989230b7604840ec83fd176a35a408442378586094416f892283bb29bc0fb8c0e83130e441618189017503be4468391017625c4081883b02720b0c6ca87750bbe15fc2be81dd079e0b7c49180ef07f2041c08482371686014c1bb8d2f081e0a4a1fcc1dd07fa0fe41438377081f365447787750cd206ec639852e87fb25c40ee8d950eea0b0c16f892303b2040c41d8139050a2a1c5da825106ee31cc46c43f985262d0c0c3c18706ed0f3e1618661017507760c482c2817702ec17182c2817702ec0cac18306ed02ee081883b0722155404782c3044223d40ca8971027236543ba8669139e190446c82df1d26248c05d89e303ba13f20cac39112e223d416186b50fea04e40ca89e2873720242be439185ba0b0a1bbc103034d0c6635184ee85b30324546833719310b5e318863e832b112c31486bd0bae0652166c37b06fa324c0408b208587126c081c2e102050ac66fe828f805a1d1213ac0db024a13e20bcc1790dbd096e1668a4e84ab0e6c18c42318ad62f12116c0a70a620cea10ac4a70fd9075e1d78ca4839f0e44244877681d303a43bb41bd8bfe0e9428e819186a616020c7c0a70f39062e46d84c90d3106063688c988283228c085410380a216da05bcc4318921fb2055c3fb0ee102661c38776812306943ae405180a20262043c2310301014602886691a06115421f82e11a5a0b9c04381bb03ae362c16484730d5a0dac351840b0766161c147408780a234b421f818b08aa362c35681110ea9014604c80ab028a04840938051031e1ba43828153021101460de80510156051409382e71a5a10d417080910322050405b85250206021c1f341bd85ce14aa055c099015634b20abc44313ae0f3c4f440ab813210d417380ab0cba39b448d818a815702640ab809f05c20b9c16180ab05d6024421a808308aa1e4c08486e9037a152c1b681cc837b18e43c9824b037907362fb8aa1000a05845eb41bd90a61e4c0de821f14cd06f63c9816102da214c10f8ba5000a2d620abc2e10122055c0c8c2eb089105ee1c08cce82b30b2c05241578122) (ReplayFast.packedGroup 6 0x155400f805902120d1c1a985810af6118c221811c82b3008c3638633094904ce0b68b64823b1654354808105961e4c6bc884d197e05ec61a405983920424085840b081a0b2c02c8131005e06fc09980c302ba16543c9805114a22a9409d89c880b3042c01982cb11c20b2c0858109010a103402c801b022605742ca811d145605640d2857b1392074c175884d142203ba0acc2cb02b2007a0aec463037a17320acc109021602142068595023a28ac0ac82f50f722aa422584131356108c1b5836282b30aec0be411d8c3e05bc523401f86a6007c2068131137a38fc084810b039a1184017818f081e15ec079ca3f03b1007e0c8844302b100162068355000a04740854005830a0d54205840d02ba04c44de8e3f081e042c084802f037e03cc00284310ab2037422982df0bde2b3c0b08bfe800b05740798355030a0014303801f05d20b1200fc40d02ba04c41aa810b014e042423089bd0a1e044420780f3000a108c51f840b005e06fc00f82690ac21c52079c40d137a04c41aa81091c7e073422180f2839b15f42ac824d01b905760ae835508160b841ff82df05ed0726221819082bb0d5416585f6823b2a440b0892502ba2f1a08cc11d0d8a09b408c418589fa0d54079c2cb0f26007e08581cd0211001627e840d0b2a102c0858109003e0b840c286091392072449280f3000a084442641c98212042c2098461005e04c46cf80c3014e04ec5e381d90ac228fc5fc418582da05845cc8bfb02bb00bc6cf40f3869a103400f84fd0b2a10ec06f80f312c2339c6578cfd02a3010c02f4005897e00140b68b9281e70424085840d09fa074c42682df1422077463381f10099007e27e85951596182421d8a910ada158455f89611591002600f83370011007e0048151003e0d0423b86bf02da2e22004c151003e2abc1998477001203cc11182b081e71184158810b051e0eec3568e5e8013007c0a88aaf066611dc35f800901e6061456784611c822b241bd815d1486288c244804a830b03cc00f8aaf066611dc0a88185006637f4203870d062a1db20c2c5df00120ff420f843082bb00cc0ef40f3871a002400f8151155e0ccc23b86bf01e600cc6fe83bb0d5a112c0a281a3035a1e1a004c01f02a22abc19984770d7e397c6a980331446001c0048a430dc603cc7174151803e05445578335157d054619f833719b9012e0c28716804b1dec0d18846803f0544012823f1a660a6c641801f03ee329a00fcd3319060c14744889d17e2000402586371a760c2422883e1080e057435680e717262bac62884e3003e124423d81c9065609fc4de4309860a3a245f88327078e05745c94305868233aa14dcb1d1a6e001c2398dfc82a31b44228830502a20024003832b116a11ec18483bf0bc508fe0128df1157d009619f802504322ae2012c23f07d6009458b83fe804b08fc20380e714de125c1f58a5907d200041f0845107a6136c3568a231a66009454086bb009618dc69d81c904fe0f445658ddd0b8d08fe34d8a8112aa28c4744889d1c6a29640008ac9053608fc1bf896905ca2442182c3051aa90c9e194832708f618aa1c1c2cb0f26193419a8b7884df2e7c0ad8c0283531184111419f84320d045624181803a01f208bc223003a18b42ea841081932a2c557821f14d1011e672833f15690076064802d008e0c3427b819f018615c4217846d0b7609bc23c842508a6399400e8117066a220c0a14117819200b4023874b09ee067c061845d030615c42dd826f022e06a4217846d1a7a39940c08cd9186e0e9c10f813b11960e0c2d644f7808e15c4217846d0c22011c2b8842f084a114c21a846d01921d2c016830d033e399400e844305be34642fe85370f4a08ee0cd81b68353011c2b8842f08da06a2023c0470b2e06a60cf834301860d0c2da404786ca03240cf8e65003a00b427b81011bea06a466c8c9919ae180c33d8c7b03f22bbc02341a9803a03240cf8e6509ee04040d480a71bea10d42cb862908860cd4650860306fa08ec41744f7819200b444543a7970a11e45f042d5828615b4043401d803a0b54279401d819200b433d8c4309e60e9c127819f003a13dc0648c4309e60e7c2cb819f04a513de1a1860f109224421d3c101086a15dc1a2439f888610d216ac575086908ce1d38e5a833f032422884730c1503260648108808f037c5998c99186e011c63d40c9886a0a3c08580851bea18b4236862706b6128472f83650c5e15542ba80c9033e0cdc66d8233142631ea119cdf519b23264435821f15de30da0cfc0df151a2ae455d8aab09ee12ec1bd839f0cea1a7c16a853d14fa08cc57940c9821618b431380c9086a18bc221828f06b6397c05480a708da37d41a08333155e067c10f8aef14d118be085862d0c4e13cc1ad462d885e0ff42724627884a11442ed45cd8016005403f85cd017116b63c3845d0fed0f260dc81a5036d088e0868435081a0f241118599818616d2111c10d086a10341e486271062189c08684350b5a10342cc813b13d60b742d589690b3a043421a840d079216b411185db17ca10d42068337066a043421a840d079216b411182df0b322fd452f862d0e39189e0868435081a0f242d682230b32176c18a8627070604ec0cd82df05ba16ac5f2829f0cd2241c4ea86e712cd189e21a840d062a04341e485ad044616642ed88470c4e))) (q (ReplayFast.packedGroup 6 0x9ca0b9c11f02e60bfc13f4173823e2c142448d1f02d21c341658595057226f45748da301ea073a08fc44b08d6119c2ca8169059609bc17580510f260a5c098842705ce06bc2d5829f192a2e0c12c87a1023e1e6a0b4c2cb08160ce42a584730b76103c43b8595026205cc17385c103fe06d40b4807300e2041c065824a82e7152c207847302620ce42ca82cb0f2605cc213427f95ba068c0da881884f3159450b85a684ef0dfc596426f85de114c22c80f305c61d6a12dcb9b11fd03e6426878f172e2ddc57886b1171502f612d806901f202f457b41ff8b82109a0ecc1ff03b1067e1a0819f04320f6c52b426d888615fa126c51f066a0cfc5584135826a1cd211fc4430b0108ee0858109114601742d041b3836617ea113c40f088617520abc15712a5087610e82268457068c417421d845608744f3422b843a0e543b642278ece274c1c789ca843b0e1c1c487768397072c0ad808e83b3399c534417589de29fc0ba8a69066a29b20bac33703fd04fe09f880f027606bc3c0408f82ea023a0e9c81312da04e441b41bd81861c320bec981036a1da2047c08f14a505d619b833f17c502962b58567014905ae1d986ac829f0b840aa414d86be0d840d083250035052629a85390f51003e0078109020e02a462140d5915a05f200bca5b02da2d3a007c00f010a0b7c06e805d0076036408082e308ba037c5798b5f05ba053406a849d09f6089c32d84f1073e110c205804b053a05242d583f1002e05ac02f8a96802f0a7c2e98016829316ac0258403020a205c52d811b82b6291206ac14d05be0364007808516be040406a82dd00fe0b8c22e8149073e126c221814f00960e6c1158533099a0a7423e828707fe13c42058175106a0fc408d826f0b72211208dc29f1072046c5cd8d41048105d61f8819b053e09bc2dc87db0fce0b5c3d9414d85be0364007808516be040406e80d505ba02a4171845d0142121423d8483098e13141b1814d029e13cc0ba81bd07e616f404a823b053d06f602584610826102c6a8417586a610d20a7c4430af90536054807f08ba089c1e7839f09d2012c39a8e110525035605480d50be605d41e740d5815203520a4c4a109d9035606a807f0be612740ba852681ab17cc289865a801f0b7c06c84470676267c085800f045e03540a48e9f073d05261e784ec81ab0be42c740c182aa1c7c30680c11801016e02d80d4815b06f419b833f1975023e19a8a56808f012c02381df08a2053c0a4808f015a103c2c481d3091102b671281df0096011c0e683eb029e052404781cb029a039c0568713051a2c12056c14d01ce0e5c3c1828d0d8a0f94221858107fa0da41f3408f962e0fd41898037091602b404741cb8aba072c19b8b8683a700cc1b5830f08fe1c02047c623011d072e19f855c808f0734712804b03be0fac0e585d50866103c1fe830b1b820bbc02387cb07260b842a041cb83be0f8c1f5845103a60734712804b01ce104c0e5830b0aa2188c18785ff06f207640c683f5052a087424d823f1a1a126413b423f839a389402580e70b0e138411f83f50529076620982c9088613e468c81d88397104c0ef83eb03a60734712804b1b820f9c2958051006e11440e5821d0b0e126c50e823f8b2a148c237851e843b14fc1c18a1f0e25072e0738dd106d2072c170853f143e087439c41df809610420ecca1d0b95074e025862d006613941b5830f08fe35f41f386ad089605520e6ce250096042c08bc033061e11fc6be84e50d5a118408b4189891e13920c2c0ef020905d6163849a80d70b8417382c90a7e2d6a025c40d030a01f420383c7039a012c22184591b2601ac58282e7059214fc2388b5a809710340c28189009603ec0258185081a0e2c03687308097073423083c7030a10341838d9309e601f40ba8a4103a60e2c51080f5009505d60e6846107760f1c0c2840d1b260f14237817506de11920e9c3bb085e108c36c8e76839b06141e3842f0862112c0a289ae83930aa44494047808e072419b8ac683930cd4023406b80da01ac39941bd95360cd454f418f889610c20c2c18f081a06140d486d88323101c2ed418f881a06a4217818f07760a3c186847d127e108a0c7c40d030b0a3c490417b86ce21ca0b9c2f3035e06941eb89c91c5a1dfa0aec28f061d04ce0f6827881e7103c21840a5994e15bc154402f882200161aa8004803f12ac0288708800b007c002840b081a042c08480f3014a04c401781bf081e030c22e80a700a2020c0998569009a0574282850903e204ec5da80810aae2f220aec56909fa168c16587931186158c6a78c8e82671034098805102e60acc30485050a1204ec5e58203175d0296079801f081a02940a286c511260574362820d040604cc27e807f05961a345ac41338b2a1824354813282bb037c1a383530d5201645b8838100990296002815d059602920aec0f302160424042800505c215a408e82df16bd03ce00f8005081a03cc0ae8185028a15a42b3870b02f62a6421d8960830b0b2c3c98569151105760a286c502ba16543048a4681e70424085801f000a102c2068131005e06fc20780c308ba029c02880f302e60acc304850902762972079c5690ace155c54c80f3152505ee51c8a8f0ac61b12052c5690149057627e8708823b05840b68b4481e71184079405982da2dba00fc40d01be) (q (ReplayFast.packedGroup 6 0x534069809d00c20d2c095821909dd018e1fd83d680c300e41a58039068e0534069803906e608fc1b982ff006615340318841040e17ac2e7877700c206aa0a6c349007104ae031854c815f081c0f4409d81a600e41fe80af013a0c041b5819f05fe04ac19181a102fa1b34229814d05be33dc06d414d889602c40548b048257015c069837300720d241fe80af013a0dac0cf8e1d0152006c22d817f083a04ac0a681f282ff00e41a3854c81a700e41fe83030d46034c1b5809d02fe067e2288321100105fe35180d306e600e41a4817f0dea0c0c180834700ae146c0cf80c50a221bba0cfc0a9099e0c8c2e583fd08da361c12785151635034e35180390602067c18f832301a5067e1fe81a10a2e3a12069c039069205fc1a38057068a1a8c06986f518b20c0c17f83690a42067c00a886d076617fc225810b01b20b7c582419f9a1e0ff400d819f05ba13220cfc3fd033e044c0aa844b0845067e2dd8114829f0a8c0a782c882ff00e40bf834f08163874393417f8a9a018c1a58726818b068436681d0808b110c123403f81b227cc58d40399be2015c1fe8039003a00fc1b5810a8073015c69980c506d2129c0cf803903a2039c28b804b0742134c022817e833f34cc02b83fd09de29fc01f820900da29b2062c0571a6603142bd853703d234cc02b87270072039c34986f5009614740bf821b008b01140cf870c829b13bc07685ca818b34cc02b8727099e031458d814d08fa12bc277820701da1ddc59d844308b21234164414d9a92001c0088e3508a20c3c0a684368433099c103877682bf057c2a3403f809600fc2084209843205fe72c817f1941015e02b81cc840f13bc53f856d089907a62f58776839b0d2c7064187830e39bc026820704122a3a0c3c18714ce01341088c2e830f061c54f82051511061e1018e2281ab0354310889482db07340b641498292074c0c3414982920b0c2b78e12838f088c0b9402380462fd20d6c2dd0b5506762b78230830f16ac0ed8a5e82ff086419f8a8c82fb0ff419781a100220d7c6a841498292061c65541498abe15ac654413b88c20dba07ac0f50a4504de4f981e881eb09140f740eb8f4a05240bf879e81cb0a7c306819d1072298c42340c387fa175205fc0bf0f0e068c38b40bf835a2c6203cc0bf130a01e43e7819b05c220c203cc0bf130a126c1578079044e156417182df13ba20c44f589110276068c16e876d12d216ac0aa82230b3a2f344ec82250472039205fc079034a06bc41885590f9d01e62218985034a06bc41880510f9d01de34482ff003900a60bc8e7f02ca00a403b80eb01ea2be41ce8ad680ef16ec014807902f202ac386845104660fba014c1791cfe00a42dd807708a20d2c1f7407780f205e473f8077017e0cb400640bf80f2030c2cc82e10fb206bc3b0407782f239fc014835702ca2efc0bc8e7f005201c403c807717aa34ac5e88137096608540808ba517ae071c56b4079805201e4233845302f239fc038842f08da01dc1da8165168e2efc05f817d100e1eda0bec2df04e902fe24d80bf0fba1b940d281af04ca0fe205fc1bb0246143c08f4079805210bc03b81791cfe0594236821d093626bc0dd811f1a862be40758adc80ef00a417f80290bda153403b844b0b3200a42f6854d00ee112c1fd8835033619a43ea407788961c341fd8835034602aa014c01d068609ec0bc8e7f048201dc12583b502ca05f45a3802900f2130457c8835017e06943ac424b803a01dc13d82e1106a068c3b84241803a1c32119c6cf1cfd009601281a314c5082e205820b0b92152a105c54b081610641218351064228cc1708d2e83ff0eb41d4841083cb0ebc1d541d5828a2c1203bc40700ed004e01d8007036609bc06f82c903ca0554007866b021639ac0618b9b02b204140ea801282b3056452f41d5820a090451d85070b7207720acc00117622a5c2a281588367104400e416998de322c0fb8a9a80df01bc2ba822302d201fc703806f0aea13140d9802f074905a6219806f0aea1752037c4c500fe381c6a782b28083177c21a40318466090a011c02306aa297a011c33f081600c45d884970416008c202833d09720102018c03104222f32018c0650062300c24a833f0816008c20284b9096e0102011c33f0d2a197c0118bb10bae0d9407d83a280832ef470e8be480470cfc20580fb0d2e1864011864b16020cfc037838100822f947078bbc8063297c19f840d095a07fc1438595049600c40b48bfd03aa00042618bcd0ac603f43bb424b94be0cfc20684e1026205b20ffc17717b907360b0815b149105b652f816d16a50726451840d1be90296052844b021604243a286e902261ab4186840d0621029608581cd02aa0b74595840d0622029c052846105ee261c08986ac814b16040e480a5117107262c08543039106fe0cb810882e7110c0a0858082d3310405484b2823f0b2c08f81730216041c0b4846309860e9468f83590dca15fc040841a82d305a40b9811f04a61e4c083810b00e60b2c13781cf081a07fc2c285930d3200340df84890eb507fe206810b08ce107435482ff04a6163423c835706960edc00681ff17a6330c646813b162107fe0b28bd10eb62f5456b8bbf038e117413c8bd6839f073c3608004839f16540e7861d145633220e7c595034a20d44e483fb199105ce08f81731b1e) (ReplayFast.packedGroup 6 0x61c0ba80a905c202b405f843b1bb20fdc0f280c30212042c0c480d10c71030e1c580c3072e08aa061c75102721c8205fc0c303bd02b6031804700720034043804b01ce061c0ba80a905c2077c22882c1054e28041fb824d0a3207943048755028a094407a40a9854214fc16480ac810f018c023804b01ce077c0068039030e021c0ba84d1042e160422182a10591021e228826d0af60b2416583730c460b9443c810b01ae0662031c6c306a6077c2f286c306a637bc265804b0d7e04d4031800d15ce03ba03dca6903da29ea004c00904ce01b439c821f01920dec5384069905a074c0ac406380960d4c0734061823a0ada021c56903b900b601682e5017e01a4006806100c602fc01c836500f6010c06281fb01a5010e0b48043015101ee1068169010e01ea030c8eb00c102a664582ab1925018603180bf005a003401c8365030e02a4085815f1066010c030844f15c2084c07882ab195102a63518373015202c429b82e701d1018e006803905fe16a40318c5d0a76102c3598375002205aa05fc02d001a00e405f80c501d604dc17480da826f0b9401640eb89fe03ac1bd8561151503ae5498201041e07d45388ac109462a0a062c2bf130902fe0068039153602fc551837b151215844f340bf953616a45448063010228b43588353153d018e393861701dd01860348776805b14fc0068039005a02fc0308c931512018c645406180c22a6c0b48211040632ec2518c2a817f003401c85a906a601f600681870e4e0c0435180a906e9018606f806100f6021c03e844f13cd021e02f8067009e29e203ecde70076017a03dcaa30422080c0fb8ccd1866128c63a406186f62a8c10881f704d633346268c74805b14fc030800d00720d945448c8b008601ec0168c9280f700e4645800d06ca16a41a98a890086061c3938c8f1b7e0b34144839880c7010c1b2802d86f612ec0348254801b0ff4006806300fa38640168d390a96054c260406387fa0034236802103be052c706402187fa0d54236400d80f603ac0438071001a028c016803907fa02fc32e85d901ba0bfc2988e2706aa1484010839f04a6018c30980c7032a143205fc07b01d6003404380bf0c9e1d6a043c02d00f603ac00680a31a7202fc3868e19138600e40438355026e385c2bd837309c22c1205fc443010f0d5421a400d80f600b401c80a3035600340438d3901d60bfc1fe84250a7602fc27083730a6d02fe38680c50f6a02fa062c3fb106a068c0cd8718810f003403d80eb0072028c0d5830105fe217401683fd045a10941dc853b0a6e0dcc08385d9053a021c0b2819e810f1cec0ad80e11721003603d80eb0072028c0d5830110ba00b40e8800d045a021c2ec80df07fa10941dc853b01160602043c039005a01ec0d580eb01460bfc0068087060221741fe8209084a14ec0eb80c4810f031c0438218801b01ec07581d100e200e405181ab06020bfc42e802d07fa0864006865d09c2109429d81d7018a078c16e88b8818b00e430980c51172136416e8dda801b00b403d80eb035600e405182ff03a2086406f800d02aa0b7410283fb03d2277c27f8049965e330c0248cb8843306f4104c7d7033620da006c0710412031c0f18143041e0a84006420985fe07a2102c261131507a60eb861311361a8a0ebc3fb13e1074603d8e19138600b43028039035634e40e889a70eed07465928af716460f6438641ab80f60d540754181995232740248b2882fb118402584550846036c72d8293003f0ddc00f40eb83be0602045c1b7033603aa03dc0a300f6102c045802d009601f4116817d09ba1b044ca8d6682fb012c3608d6718ba053629b88b8811701ec016804b081601f411687631bc20b3c2f280db0d8214dc06d836d0fbd01ee228854c80a72e6c5e8402d85be014c03d802d06aa0632016c07b00a6053417e86a301160bac16f802d0072028c00e82ff060211041e582c90af6075c10b81e102f901ee029814d05fa1a8c04582eb05be00b401c80a30d72015403d801b06aa0c041e5857b042e13540f0853f0356055400685be83570ebc22f419f833e2f142ad8bc8833f15842b68bf2829b014c16f802d0146053403d8921031a015457786b8831b00b43b1801d00f624840258ddd014e37840738ae682ff029c0c6414d86aa053402982eb05be028c0bf82df0f91065618e8205028505fe1fe84c90d5e02aa0bec61304a60fec33483d6829b0b9401c802d00a6022c1aa83010882121c0a682eb047a0b7c0518155007219a412982d5117105361d781d71a2e090a03ac2e502a9014e0168039014601f420a80751bbe0d54180824f00a60f2c24385ed0e1a05340be8086829b093c386814d02fb0b942d8414d832a050a095c44309d503fe0ed81d31799034e630837b18d102ae45c88c1089d028e1ab835d00fa0276025801c80c303fc3bb82710eb900e601c834705fe015c030809d09c215342288493065d027601c834705fe015c030834901a60c7c26b884b021628740558772812f0ff40d0835f13dd018601c834b012e04ac030814d013a00e418083730af60f2c4628318812f04ac01c83fd012e028c17f836b033e08ea095c061029a034c01c834b030e04ac20582c91c3a02bc10380a705ce22e2095c03901a60534030834b07fa00cc1b5812b0b2e025c053819f1c3a081c45c412b8072)))) (q (q (ReplayFast.packedGroup 6 0x17042ca8427114a06bc0f78cd4802b11b4004854b05ce002c002808905de16ac02885b70262063c2cf801500fe10fc02682c50b820464020c8a51705005617086068017002c0218051009d002e021800b002a0144020810b017200242db836308fa3612020c04108d9013e00582e7001216dc22582e10592108c72d83b1087a1002021c46d0012010c06586e908821d12026c44b0846014400485b7026211b4002818f05d6002c0898d9700c20d640be404b886a00242a58331059210ec1f64031801201cc01885b708ea3562018c10f001201cc0388d691b46114405a812d1ab200c416e85a50c0e01fc21c404797361fba022c1c906b5010e084804186aa002201fc2b50ed500f61428114807314d412e87c105a60f0a013c007088615d41658793005d007625a875a80130074004804b0781002601f801d051e149402181ff1d3a079406680090b8a15e4053802708761b92013c041003a010c1dd8411007e108414780cd0af20dc402a80a71cb607940ff8e9d0b8a002401c80270af614dc114836d0f29009e021828f003a0eec01f80cd0af2029c72d80410856009c6ba84af03fe00246e68525007a00e468c83d50886063414a80f8808700fc01e828f0bfe007404e841102ba01141fe817f0085011601f82e706f20bbc1e64043807a0a3c020809d02ba1d6c00e8411007e0ff427c8dc907ee0b7427a40418216029c01f803d00720a3c00e86d90d5a045c72d81ca807f007422881a9036500f600e819104ae057201cc09d056100de2218222805f01e41358277197900b611b8548800f001c21a4011895226c2003c3550022114408685251161000e001802d000e2f9c19b80a314c1001e01680031a6e2c74003810d1bf900b60018bf7067e0cd4530805717cd000e21a835506a62fdc1a38be7096e103453080fb07e205dc01b8bdf005a0d941fe8301007a10c4581844b000612f40858d6b0ded000e20f8bff0ac60e045d98285000500b62eb83111766129c1c0856317fd008e0d18090803317a441f4011844606ca006c041003a00443c6840f08ba0e942a588451072003441a8281101a19a40a2893b024e01c454a818b02110036008878d074a21141fc839f103a003403b882b085a142c22282650fe500461cf81af103900361cf881d057e1fca004c039001a004400c800900460d6c250803f005e037c2d48a19005a0b2402380430d46013439182e50249010e16483fd05ca11b406f80d901c602c43c1402f805e0044006803906b602ec017805b001a004401c802306b612840048a1909da12c42d482ff06ca29ac036804f008a010a027c1d7074619d46b0831b00c6019c0278a8280db01ec101880480c70dec18b405b8032004400486690b2e22e400680110046002401c85a906b6128450c86150d46013439185570c0201161b9810a805f00fc011800d002200e4181835b0942002400c8777005e011429a85a9143216cc01682c9008e31a45498cb703e2181c02686a30d26343a023c2e502bd01163bd803f8046002400c8469005900be00c8757002206bc38b8475034a1c82011c023001300441fe842500220064017801d08962c14008802f007200341ad8019007e0b6421a8577083e131400e80790136340c0598008807f37bc1ad402f801a004401c835b09d2128404b836b0342085c21a85750a01006600883fd08da0e7c0178019001a004401c84350b52020404a843b05be0492017c5ed00330064008802f08a213cc2218502805f004400e800d007201b4011807904be1c32011c4f300330034008803906b500460088023008e0c04031800d005e160c095826d0886011406c85810d461a1400c402f801a011c20580110046012c03e82e1010200bc16e8ddb05c600fc0de853100b62e6c16f80db017a030201fce1105be078a017c00d0096011c205801105c202040a2802f007e0a34500851901a900fe00680470816008c0088145007d00be0088145001a012c023840b00460b8404083010d461aa42fa85911d16376c171802e81030b740aa407d801a018c023840b0022008c18080af0e4e1a8c35489b118b20b0401fcddb05c60b840aa802f81ca05b2008c011005e008c0ea4011808e004401682c9001a018c011830113620a840574011805e008c02383010816018c025800d007201e401f801103fa2c140ec82cb0b160df42c88ae703e6048406c83b3079615fc09d857a802300fc01180470816018c025800d002215fc1de857b030e118410b82c9054a0dbc0f083b3022211240304011808e0c04205806300960f2c34283750d6600441d980810b0100fe0178023008e0c04205806300961a8c01f807d07960dd43598011048e0ecc040c4610d5901f629080630af500fe29080630af6018c00683cb007d00be023802f0d9200b2017c04706020034031802f0a421a8c3648186805f018c006857b079600bc3648726805f020426881e70981008e0238063009600340118173021600bc1b982e70af60b2403e402f801a018c025802302e6042c053875a8047011c011802d05920b9c0118063001a00bc30a86a2805f042c084866906e6021c45c4023808e0c0420580630096003430a8109059e1a8c085818706e600bc05282c105c2376c04381d303b6008a043c207010214da023c0630096003401c81df01ce011c228808f010e) (q (ReplayFast.packedGroup 6 0xa1422e80a71b360a2c3f885090d75003e00881090016000c223810b010a2d7c57980a10012006c00e82e3001e025400b840b081a186c09781bd05ba16ac5cd801e801f003c00e82e300060492007c01d0016003c171800905e60044084810b010a000c06e805d00762d7c57980df0aaa01e422185c3044200540de81ad05ba2e6c00f837b176e2f040998ba6803f2eb452d8bbb180207c408240158022042c005801d001e00242218221006e01e42aa8109010a000c06e805d0076111c5af8af30142037c735812f06ca01841d186750a9e005400f8017802e058408d401f86f6139c4848a7a802b00541bd8026803b00ac008801b059604240058003088e06ec2f3401b8022042408580850016000c06e803b16be2bcc00480df00360bec21d8443087e0b740078d450a52313c105818500d1006e008810902160214005800316be09a400d83c905d2007200dc0110212042c042800b00062d7c57982690036127c06e805d088e0284004826f00f20bc41bd82ad02ce102c2068e7318b60a4422e812e803b14fc00f401b8022042408580850016000c5af80dd00121e4c471801b081a26f2001c2e500050066005857b0299000e00c800305be004408480d10016008400f801d05890086005801d0b81007e008800b0012037c00d840b069a0554134801f02c22f440a88bbe803f2944544856103a5006e02081028033000c16f80110212002c0048079059214fc015840f0a96094c0aa8a1b04d20dec029400385be004408480d1000615ec0048109021602140058141081a00cc021801b0dde048c3ad400385be002c004800308a2102c2f680b50f6d000e005815505be0044176801f02920584001819d0dae006200fc00b02aa0b7c129801102120344303801f058a12d445c813f033d007e03f843305be004408480d1001609a400f893b006a17040c3844f09bd007e0058b13117200e401f844e802300241ab8011001201c40e640118012001c2ef807300160044228840b0bda152c23985bb016a08542f88433016e17e412184b30f6e14dc02580310b3634c421d88e5052a070a008c01f000e10ec16e800b02aa0084136801105be022c38d802904b6067a014c5ab112603fc0e981f9177500860048007087e09b4038800b081e117440384e1127606f47288669028a00842ca81010a5a11e413e85370ff6075c3048192803f0024038802b081e24ec00f80290011007e207800900e224ec00f4029823e1e4c1658101005d004600480710022326c66f8561005200f403c837f166a040408f84b5005500f600480710016137c45c840f08ba24ec041895318721fec0e281a5117900a60088cdf000e002c136843b05be03840458be308f20512008c009000e01cc038800b00ae0044027843f00aa01646548c8517e6058c0b2815b199a33b45ca840d082600846f08e5b026200f416e8c5303da00a2010c00908ba24ec334802080b30024003843f087601c41bd8059081e1174403893b037a19a4296853702ad016600582df01150156027800b0101013e005804f08f2055402a837b06fa2d0417285d880ab002c0a28b12809f015c008804f00aa117402c82cb08350166005837709bd015600583771171013e008800900e2002c25a88b90dca2c4c0cf837b009e056c6548c85172a07b41428c52802300240388007001601e42bd844300aa0dec1be8ca9190a2d04080811f096a1b940f681f518a6333400882a30e222e5202bc0070016015c063805900f2110c1bd837d19f62d042ec8bf307ba094a02cc00900ae01c40f182dd001201c40f180c705d2002c12983c919f60f745f98479054a2e540b78ccc80af0b9468d84d500aa0e1417682df0016055400480070bbe01c406f82530286104c015853f030624ec22786a704c50156003807908860b241bd853f1999013e0278ca9191e0dec062404f8016094c004807101be013c23c80551172103c49d8953057a2f54666813d00bd01560cf81630da9013e005814501550116022810a809b069c1c84047801604244cd810a8087042c02184731145010e084810b010a002c03a8b5e8057002c3ad40298902011a010c52d0009002e177802100160024173852f0bbe01442db8029035e10243d883df0fa900a60058021001217b402887ea8043002c00485ed05ce16ac29782eb0056036c22182990042002c01483fd0896042408586e906d606fc70d816c80570b84015800b001217b417385ab05d606e414c85550042042406780df03c614fc1648c95154e395c63c402180420022015c00b001217b417385ab05c20a6429f82c919a500a600480730505002e170800a804f009c0fb82031821009e53881ed1505005603680591515002e00580150826001c084819705ce0b2400580150826001c004840b05de0b9c028853f004e16ac452816117b9009e452806a802b0b9c00a8027059205e429f8e80804f005426082e7001600242db8073020214fc16480291a7e2b94646822f02f6331200ac2e705de112c2d7800b0866106402882eb001216dc00a8147029607ac164853f008201940398de10dd20704083808d1c0a00ac14b86b90c4a009a020c10905a2042a00ac051001216dc3768d59059222942d5853f002a05c466540158b560102005c0430012002c02885b7031e152c17782e70b5600542218463058a) (ReplayFast.packedGroup 4 0x2e00189ae8013001440e8003000f06d439240058046000e0018009001e001c0058005096a01c408480d10a76036c2ee80f28017002c003800f08ba000c29683cf0059001600780070006002400280b50a760b7c00480050016001c001800f081e152c026800d06b601bc264400d8006001c0078009000a02d42298d19001a027c0058311001201c4403800e801b1384007400b8cd2003a003c00f0cd2003c009800904de1554207854b037a000c026845d0016037c003857308c615d400880711276047c1658793000a024c08081cf001a012409481a502e2105c5bf401180060024207854b009a04241ad8745081a001418884b508f611f40688552800f000c004800f081e152c0268007002210d41a9800880270024137840f0a96000c00582df093619a42218037028a391400381c71d2a092411a804709f60b74009400f8012003c0158443073e001c1a981c6802301142c0400f8056000c17182df01b5000e00580110212042c042800301ba017400780450af6005400b801905c6022a00bc0150022042408580850016000c06e805d001e0d6c0048045000a102c29b857b01be060c05381bd05161a9c40d82e3036d0056008810902160214005800301ba0174007835b00120114002840d0a6e15ec2238b5f15e602841348017025e))) (q (ReplayFast.packedGroup 3 0x1400180010b0e1d72000c00900061ce42e88777000211cc3bc8dcf0ee20b6c006400180061834000400780061d72002c00f000a004c16e80068027068c004844b107e00461c78830801f000c228870c800f000c228844b08a619f40004005800a000c22580071039003621481b08003096c00185ab02aa2f3400080fd01ee03b452f8ad91a862c02000c5ab02aa2f3400480030eee15b42b0856917ea30046e580008013003416f8009001e3634004c0510011003600682e1002200340288d8c80230034028800f8006115a006c00905c6000c004844305f603640058227037a0b740a785ab173627cc58080250cf9) (q (ReplayFast.packedGroup 2 0x68c0084003801200041708003133a0e3c4c24003836a0006001876d0012000c00080990ecd0006002805100061efc00040058002000c4dd40018006000416e875c80030004003800307fa13e43bd400180020b840034001800a0004681800a800b002400180050ba21ddc2f085b30b0e1de2000c0030e4a) (ReplayFast.packedGroup 0 0x10012000c6d080010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20926 : (runProg 6 (evenMask 217) (s20926,get4 s20926 0) p20926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h80 h84 h88 h95 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20926 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5227 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1000,Z5865,Z1000,Z1000⟩,⟨(R u12 Z2255 12),Z7393,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3305⟩,⟨⟨(R u1 Z195 1),(R Z5398 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,Z6813,Z1328,Z1328⟩,⟨(R u113 Z2510 113),Z7614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3722⟩,⟨⟨Z380,Z5547,Z380,Z380⟩,⟨(R u98 Z1750 98),Z7066,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2731 u85 85) u125 125),Z7846,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,(R (R (R Z4638 u60 60) u103 103) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5725 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1996,Z7245,Z1996,Z1996⟩,(R (R Z2892 u88 88) u104 104),Z5061⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5269 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z6725,Z1111,Z1111⟩,⟨(R u109 Z2322 109),(R Z7507 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨Z285,Z5419,Z285,Z285⟩,⟨(R u95 Z1391 95),Z6834,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7667 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3821⟩,⟨⟨Z491,Z5577,Z491,Z491⟩,⟨Z1800,(R Z7107 u88 88),Z1800,Z1800⟩,Z2776,(R Z4776 u103 103)⟩,⟨⟨(R u16 Z781 16),Z5749,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u40 Z2055 40),Z7307,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R Z3023 u60 60),Z5108⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5308,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u31 31),Z6758,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2365 109),Z7537,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3530⟩,⟨⟨Z310,Z5467,Z310,Z310⟩,⟨Z1440,Z6870,Z1440,Z1440⟩,⟨(R u49 Z2590 49),Z7703,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3882⟩,⟨⟨Z528,(R (R Z5622 u60 60) u124 124),Z528,Z528⟩,⟨(R u40 Z1836 40),Z7159,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2817,(R Z4818 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5783 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z2171 98),(R Z7334 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3182,Z5147⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5347 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,Z6778,Z1210,Z1210⟩,⟨Z2467,(R Z7569 u88 88),Z2467,Z2467⟩,Z3596⟩,⟨⟨Z354,Z5509,Z354,Z354⟩,⟨(R u95 (R u93 Z1582 93) 95),(R Z6976 u88 88),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2651,Z7784,Z2651,Z2651⟩,Z4234⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5664 u103 103),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u109 Z1906 109),Z7210,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u40 Z2850 40),Z4863⟩,⟨⟨Z980,(R Z5828 u103 103),Z980,Z980⟩,⟨Z2217,Z7363,Z2217,Z2217⟩,Z3266,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z5869 u60 60) u124 124),Z1004,Z1004⟩,⟨Z2270,Z7492,Z2270,Z2270⟩,(R Z3313 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R Z6818 u88 88),Z1349,Z1349⟩,⟨(R u113 Z2515 113),Z7625,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3741⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5558,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7084,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2750,Z4706⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5733,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u40 Z2034 40),Z7260,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2946,Z5068⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5281,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),Z6735,(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R u45 Z2335 45),(R Z7511 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3460⟩,⟨⟨Z289,(R (R Z5428 u60 60) u124 124),Z289,Z289⟩,⟨Z1396,Z6838,Z1396,Z1396⟩,⟨(R u113 Z2555 113),(R Z7674 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩,⟨⟨Z503,(R (R Z5581 u60 60) u124 124),Z503,Z503⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7114 u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2782,(R Z4785 u84 84)⟩,⟨⟨(R u16 Z785 16),(R (R Z5758 u60 60) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u109 Z2115 109),Z7313,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3047 u124 124),Z5114⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5313 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u95 Z1192 95),Z6762,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R u45 Z2395 45),Z7548,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3546⟩,⟨⟨Z325,Z5475,Z325,Z325⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6874,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2604 113),Z7715,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3886⟩,⟨⟨Z554,Z5638,Z554,Z554⟩,⟨(R u98 Z1847 98),Z7179,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2834 u103 103),Z4825⟩,⟨⟨Z907,Z5788,Z907,Z907⟩,⟨Z2178,(R Z7339 u88 88),Z2178,Z2178⟩,(R Z3205 u125 125),Z5158⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1214,Z6797,Z1214,Z1214⟩,⟨(R Z2484 u80 80),(R Z7574 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3620⟩,⟨⟨(R u40 Z360 40),Z5520,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z6989,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2660,Z7789,Z2660,Z2660⟩,(R (R (R Z4302 u60 60) u84 84) u124 124)⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u98 Z1956 98),Z7220,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u40 Z2856 40),(R Z4876 u103 103)⟩,⟨⟨(R Z986 u84 84),(R Z5833 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2223,Z7377,Z2223,Z2223⟩,Z3273,(R Z5194 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5253,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z6113,Z1008,Z1008⟩,⟨(R (R Z2292 u76 76) u124 124),Z7497,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3339⟩,⟨⟨Z269,(R Z5411 u84 84),Z269,Z269⟩,⟨(R (R Z1356 u89 89) u94 94),(R Z6824 u88 88),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2522,(R Z7638 u88 88),Z2522,Z2522⟩,Z3793⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7090,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2763,Z4751⟩,⟨⟨Z724,(R (R Z5740 u60 60) u124 124),Z724,Z724⟩,⟨(R u40 Z2042 40),Z7274,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R Z2993 u124 124),(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z6743,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u109 Z2357 109),Z7517,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨Z293,Z5439,Z293,Z293⟩,⟨(R u12 Z1416 12),Z6853,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2575,(R Z7680 u88 88),Z2575,Z2575⟩,Z3866⟩,⟨⟨(R Z508 u76 76),(R (R Z5595 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1818,Z7124,Z1818,Z1818⟩,Z2786,(R (R Z4791 u84 84) u103 103)⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z5764 u103 103),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u109 Z2128 109),Z7318,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3051,(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5323 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,Z6768,Z1202,Z1202⟩,⟨(R u109 Z2409 109),Z7552,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨Z332,(R (R (R Z5485 u60 60) u103 103) u124 124),Z332,Z332⟩,⟨(R (R u29 Z1483 29) u31 31),Z6879,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R u113 Z2614 113),Z7725,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4038 u60 60) u124 124)⟩,⟨⟨(R Z559 u76 76),Z5646,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1854,Z7185,Z1854,Z1854⟩,(R Z2838 u103 103),(R Z4841 u103 103)⟩,⟨⟨(R Z932 u84 84),Z5810,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2185,Z7344,Z2185,Z2185⟩,Z3211,(R Z5171 u103 103)⟩⟩,⟨⟨⟨Z174,(R (R (R Z5370 u60 60) u84 84) u124 124),Z174,Z174⟩,⟨Z1219,Z6802,Z1219,Z1219⟩,⟨(R u49 Z2490 49),Z7581,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩,⟨⟨(R u40 Z366 40),Z5527,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u95 Z1604 95),Z7050,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7825,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4402⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z5699 u60 60) u124 124),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u98 Z1968 98),(R Z7232 u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2867,(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z992,(R (R Z5847 u60 60) u124 124),Z992,Z992⟩,⟨Z2238,Z7383,Z2238,Z2238⟩,Z3280,(R Z5204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5260 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,Z6683,Z1096,Z1096⟩,⟨(R u109 Z2314 109),(R Z7501 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩,⟨⟨Z281,(R (R (R Z5415 u60 60) u84 84) u124 124),Z281,Z281⟩,⟨Z1368,(R Z6828 u88 88),Z1368,Z1368⟩,⟨(R u49 Z2529 49),(R Z7653 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3800⟩,⟨⟨(R u12 Z471 12),(R (R Z5569 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1788,Z7094,Z1788,Z1788⟩,Z2771,Z4761⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5745,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u40 Z2051 40),Z7284,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R Z2998 u124 124),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5300 u60 60) u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1155,(R Z6752 u88 88),Z1155,Z1155⟩,⟨(R u109 Z2361 109),Z7533,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3501⟩,⟨⟨Z298,Z5449,Z298,Z298⟩,⟨Z1424,Z6864,Z1424,Z1424⟩,⟨(R u49 Z2579 49),Z7698,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3875⟩,⟨⟨(R u12 Z518 12),(R (R Z5614 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1826,Z7152,Z1826,Z1826⟩,Z2797,(R (R Z4810 u60 60) u124 124)⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5776 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z2159,Z7325,Z2159,Z2159⟩,Z3169,(R Z5140 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5332 u84 84) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z6774,Z1206,Z1206⟩,⟨Z2435,Z7558,Z2435,Z2435⟩,Z3589⟩,⟨⟨(R Z350 u103 103),(R (R Z5500 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1507 29),Z6930,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2626,Z7777,Z2626,Z2626⟩,(R Z4190 u84 84)⟩,⟨⟨(R Z563 u76 76),(R (R Z5651 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1864,Z7204,Z1864,Z1864⟩,Z2844,Z4852⟩,⟨⟨Z941,(R (R (R Z5820 u60 60) u103 103) u124 124),Z941,Z941⟩,⟨Z2198,Z7349,Z2198,Z2198⟩,(R Z3237 u31 31),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5378 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1226,Z6807,Z1226,Z1226⟩,⟨(R u49 Z2505 49),Z7586,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3694⟩,⟨⟨(R u16 Z370 16),Z5538,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u95 Z1639 95),Z7057,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2705,Z7836,Z2705,Z2705⟩,Z4418⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z5712,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u40 Z1982 40),Z7239,(R u40 Z1982 40),(R u40 Z1982 40)⟩,(R Z2888 u88 88),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨Z996,(R (R Z5860 u60 60) u124 124),Z996,Z996⟩,⟨Z2242,Z7388,Z2242,Z2242⟩,Z3293,Z5217⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5230,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R (R Z5866 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u12 Z2257 12),Z7395,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3306⟩,⟨⟨Z218,(R Z5399 u84 84),Z218,Z218⟩,⟨Z1330,Z6814,Z1330,Z1330⟩,⟨(R u113 Z2511 113),Z7618,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3729⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5548 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u98 Z1751 98),Z7067,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2734,(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z671,(R Z5728 u103 103),Z671,Z671⟩,⟨(R u40 Z2031 40),Z7246,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u49 Z2895 49),Z5062⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5274 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z6726,Z1114,Z1114⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7508 u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3385⟩,⟨⟨Z286,Z5420,Z286,Z286⟩,⟨(R u95 Z1392 95),Z6835,(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u113 Z2552 113),(R Z7669 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3823⟩,⟨⟨Z492,(R (R Z5578 u60 60) u124 124),Z492,Z492⟩,⟨Z1801,(R Z7109 u88 88),Z1801,Z1801⟩,Z2779,Z4779⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z5750 u60 60) u124 124),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u40 Z2056 40),(R Z7308 u88 88),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R Z3024 u60 60),Z5109⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5309,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1170 u31 31),Z6759,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2382,Z7538,Z2382,Z2382⟩,Z3538⟩,⟨⟨Z320,Z5468,Z320,Z320⟩,⟨(R (R Z1460 u76 76) u84 84),Z6871,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u49 Z2591 49),Z7712,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3883⟩,⟨⟨Z531,Z5623,Z531,Z531⟩,⟨(R u40 Z1837 40),Z7165,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2820,Z4819⟩,⟨⟨Z883,Z5785,Z883,Z883⟩,⟨Z2175,(R Z7336 u88 88),Z2175,Z2175⟩,Z3183,Z5152⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1211,Z6793,Z1211,Z1211⟩,⟨Z2473,(R Z7571 u88 88),Z2473,Z2473⟩,Z3613⟩,⟨⟨(R u40 Z357 40),(R Z5513 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z6978 u88 88),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R Z2652 u60 60),Z7785,(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5667,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7211,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u40 Z2852 40),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2219,Z7364,Z2219,Z2219⟩,Z3267,(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5242,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5870 u60 60) u124 124),Z1005,Z1005⟩,⟨Z2273,Z7494,Z2273,Z2273⟩,Z3314⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z5408 u84 84),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1353,(R Z6820 u88 88),Z1353,Z1353⟩,⟨(R u113 Z2517 113),(R Z7634 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5560 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7086,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2754,(R (R Z4710 u60 60) u124 124)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),Z5734,(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R u40 Z2036 40),Z7262,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2965,Z5069⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5282 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R Z6736 u88 88),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨(R u45 Z2336 45),Z7513,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z290,Z5429,Z290,Z290⟩,⟨Z1406,Z6849,Z1406,Z1406⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7677 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3855⟩,⟨⟨Z504,(R (R Z5585 u60 60) u124 124),Z504,Z504⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7117 u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2783,(R Z4786 u84 84)⟩,⟨⟨(R u16 Z787 16),Z5759,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 Z2116 109),Z7314,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3048 u124 124),Z5116⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5316 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,Z6763,Z1193,Z1193⟩,⟨(R u45 Z2396 45),Z7549,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3547⟩,⟨⟨Z328,(R (R Z5478 u60 60) u124 124),Z328,Z328⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6875,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2605 113),Z7716,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3889⟩,⟨⟨Z556,(R (R Z5640 u60 60) u124 124),Z556,Z556⟩,⟨(R u98 Z1848 98),Z7181,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2835,Z4831⟩,⟨⟨Z926,(R (R (R Z5793 u60 60) u103 103) u124 124),Z926,Z926⟩,⟨(R u98 Z2179 98),(R Z7340 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R (R Z3207 u94 94) u125 125),(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5363 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1215,Z6799,Z1215,Z1215⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7575 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3642⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z5523,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R u95 (R u93 Z1593 93) 95),Z7022,(R u95 (R u93 Z1593 93) 95),(R u95 (R u93 Z1593 93) 95)⟩,⟨Z2666,Z7818,Z2666,Z2666⟩,Z4330⟩,⟨⟨(R u12 Z575 12),Z5688,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u98 Z1957 98),Z7223,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u40 Z2857 40),(R Z4879 u103 103)⟩,⟨⟨Z988,(R (R (R Z5836 u60 60) u103 103) u124 124),Z988,Z988⟩,⟨Z2224,Z7379,Z2224,Z2224⟩,Z3274,(R Z5197 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z6115,Z1009,Z1009⟩,⟨(R (R Z2293 u76 76) u124 124),Z7498,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3351⟩,⟨⟨Z275,(R (R (R Z5412 u60 60) u84 84) u124 124),Z275,Z275⟩,⟨(R (R Z1358 u89 89) u94 94),(R Z6825 u88 88),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u49 Z2523 49),(R Z7639 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3794⟩,⟨⟨(R u65 Z447 65),(R Z5564 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,Z7091,Z1765,Z1765⟩,Z2764,Z4755⟩,⟨⟨(R u16 Z729 16),Z5742,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u40 Z2043 40),Z7278,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R Z2994 u124 124),(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5291 u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1148,Z6748,Z1148,Z1148⟩,⟨(R u109 Z2358 109),Z7518,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3489⟩,⟨⟨Z294,(R (R Z5440 u60 60) u124 124),Z294,Z294⟩,⟨Z1418,Z6854,Z1418,Z1418⟩,⟨(R u49 Z2576 49),(R Z7681 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩,⟨⟨(R Z509 u76 76),Z5601,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u40 Z1823 40),Z7138,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2787,(R (R (R Z4796 u60 60) u84 84) u124 124)⟩,⟨⟨(R u16 Z791 16),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z2133 u97 97),Z7319,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3115 29) 45),Z5136⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z6770,Z1203,Z1203⟩,⟨(R u109 Z2411 109),Z7553,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3574⟩,⟨⟨Z347,Z5489,Z347,Z347⟩,⟨(R u29 Z1502 29),Z6880,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2615 113),Z7728,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4126 u84 84)⟩,⟨⟨(R Z560 u76 76),(R (R Z5647 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u98 Z1858 98),Z7186,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R Z2839 u103 103),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨(R Z933 u84 84),(R (R Z5811 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2189,Z7346,Z2189,Z2189⟩,Z3216,Z5174⟩⟩,⟨⟨⟨Z180,(R Z5371 u84 84),Z180,Z180⟩,⟨Z1220,Z6803,Z1220,Z1220⟩,⟨(R u49 Z2491 49),Z7582,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3651⟩,⟨⟨(R u16 Z367 16),Z5531,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1606,Z7054,Z1606,Z1606⟩,⟨(R (R Z2679 u84 84) u124 124),Z7832,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z4406⟩,⟨⟨(R u12 Z579 12),Z5701,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u98 Z1969 98),(R Z7233 u88 88),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2868,(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z993,(R (R Z5854 u60 60) u124 124),Z993,Z993⟩,⟨Z2239,Z7384,Z2239,Z2239⟩,Z3284,(R (R (R Z5205 u60 60) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5264,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1106,Z6713,Z1106,Z1106⟩,⟨(R u109 Z2315 109),(R Z7503 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨Z282,(R (R (R Z5416 u60 60) u84 84) u124 124),Z282,Z282⟩,⟨Z1380,Z6830,Z1380,Z1380⟩,⟨(R u49 Z2531 49),(R Z7654 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3808⟩,⟨⟨(R u12 Z472 12),Z5573,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1789,(R Z7095 u88 88),Z1789,Z1789⟩,Z2772,Z4763⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5746,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u40 Z2052 40),Z7285,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2999,Z5102⟩⟩,⟨⟨⟨Z88,(R (R Z5304 u60 60) u124 124),Z88,Z88⟩,⟨Z1158,Z6753,Z1158,Z1158⟩,⟨(R u109 Z2362 109),Z7534,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3505⟩,⟨⟨Z300,Z5459,Z300,Z300⟩,⟨(R u12 Z1425 12),Z6865,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2587 49),Z7699,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3876⟩,⟨⟨(R u12 Z519 12),Z5618,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1827,Z7154,Z1827,Z1827⟩,Z2807,Z4813⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5780 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z2164 98),Z7328,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3170,Z5141⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5335 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1207,Z6775,Z1207,Z1207⟩,⟨(R u40 Z2452 40),Z7559,(R u40 Z2452 40),(R u40 Z2452 40)⟩,Z3591⟩,⟨⟨(R Z351 u103 103),Z5501,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1509 29),(R Z6947 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2628,Z7778,Z2628,Z2628⟩,Z4198⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5658,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R Z1869 u104 104),Z7206,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u40 Z2846 40),Z4855⟩,⟨⟨Z959,(R Z5824 u103 103),Z959,Z959⟩,⟨Z2199,Z7350,Z2199,Z2199⟩,Z3242,Z5181⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5385 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z6809,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2506 113),Z7598,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3696⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R (R Z5539 u60 60) u124 124),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z7059,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2708 113),Z7838,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z5714 u60 60) u124 124),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u40 Z1983 40),Z7241,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4902 u60 60) u124 124)⟩,⟨⟨Z997,(R (R Z5861 u60 60) u124 124),Z997,Z997⟩,⟨(R u12 Z2246 12),Z7389,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3298,Z5218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,(R (R Z5867 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z2263 u60 60),(R Z7489 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3310⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z6815,Z1347,Z1347⟩,⟨(R u113 Z2512 113),Z7619,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5550,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u98 Z1755 98),Z7082,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2748,Z4694⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u40 Z2032 40),Z7258,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u113 Z2921 113),Z5064⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z6732,Z1119,Z1119⟩,⟨Z2329,(R Z7509 u88 88),Z2329,Z2329⟩,Z3390⟩,⟨⟨Z287,Z5425,Z287,Z287⟩,⟨Z1394,Z6836,Z1394,Z1394⟩,⟨(R u113 Z2553 113),(R Z7671 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3825⟩,⟨⟨Z495,Z5579,Z495,Z495⟩,⟨Z1811,(R Z7111 u88 88),Z1811,Z1811⟩,Z2780,(R (R Z4781 u60 60) u124 124)⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R Z5751 u60 60) u124 124),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u45 Z2084 45),Z7309,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3044,Z5111⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5310 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1172 u31 31),Z6760,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u45 Z2393 45),Z7546,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3540⟩,⟨⟨Z322,Z5469,Z322,Z322⟩,⟨(R (R Z1462 u76 76) u124 124),Z6872,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2602 113),Z7713,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩,⟨⟨Z538,(R (R (R Z5629 u60 60) u103 103) u124 124),Z538,Z538⟩,⟨Z1838,(R Z7176 u88 88),Z1838,Z1838⟩,Z2828,Z4822⟩,⟨⟨Z894,(R (R Z5786 u60 60) u124 124),Z894,Z894⟩,⟨(R u98 Z2176 98),(R Z7337 u88 88),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3195,(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5357 u84 84),Z141,Z141⟩,⟨Z1212,(R Z6794 u88 88),Z1212,Z1212⟩,⟨(R Z2482 u104 104),(R Z7572 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3615⟩,⟨⟨(R u16 Z358 16),Z5516,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z6985,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R Z2653 u60 60),Z7786,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z4250⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z5669 u60 60) u124 124),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1924,Z7212,Z1924,Z1924⟩,Z2853,Z4866⟩,⟨⟨(R Z984 u84 84),(R Z5831 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2220,Z7368,Z2220,Z2220⟩,Z3268,(R (R Z5191 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5244 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z5871,Z1006,Z1006⟩,⟨Z2279,Z7495,Z2279,Z2279⟩,Z3317⟩,⟨⟨Z247,(R (R (R Z5409 u60 60) u84 84) u124 124),Z247,Z247⟩,⟨(R (R Z1354 u89 89) u94 94),(R Z6822 u88 88),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u113 Z2519 113),(R Z7636 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨Z406,(R Z5561 u103 103),Z406,Z406⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7088,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2757,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z5735 u60 60) u124 124),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨(R u40 Z2037 40),Z7263,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z2979,(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5283,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6737,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u45 Z2337 45),Z7515,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨Z291,Z5434,Z291,Z291⟩,⟨(R Z1410 u89 89),Z6850,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u113 Z2557 113),(R Z7678 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3857⟩,⟨⟨(R Z506 u76 76),Z5586,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1815 u97 97),Z7119,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2784,(R Z4787 u84 84)⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z5762 u103 103),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u109 Z2121 109),Z7316,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3049 u124 124),Z5118⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5318 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u95 Z1194 95),Z6765,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u45 Z2397 45),Z7550,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3563⟩,⟨⟨Z329,(R Z5482 u103 103),Z329,Z329⟩,⟨(R u29 Z1469 29),Z6876,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2612 113),Z7719,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4030⟩,⟨⟨Z557,(R (R Z5644 u60 60) u124 124),Z557,Z557⟩,⟨Z1852,Z7183,Z1852,Z1852⟩,(R Z2836 u103 103),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨(R Z930 u84 84),(R (R Z5804 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u98 Z2180 98),(R Z7341 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R (R Z3208 u94 94) u125 125),(R Z5168 u103 103)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5368 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1216,Z6800,Z1216,Z1216⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7577 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3645⟩,⟨⟨(R u40 Z363 40),(R Z5524 u103 103),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z7029,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7819,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z5694,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1960,(R Z7227 u88 88),Z1960,Z1960⟩,(R u40 Z2859 40),(R (R (R Z4880 u60 60) u103 103) u124 124)⟩,⟨⟨Z990,(R (R Z5840 u60 60) u124 124),Z990,Z990⟩,⟨Z2236,Z7380,Z2236,Z2236⟩,Z3278,(R (R Z5200 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5255 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z6525,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2312 45),Z7499,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3352⟩,⟨⟨Z276,(R Z5413 u84 84),Z276,Z276⟩,⟨(R Z1359 u94 94),(R Z6826 u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u49 Z2524 49),(R Z7641 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3795⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5567,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1770,Z7092,Z1770,Z1770⟩,Z2769,Z4758⟩,⟨⟨(R Z750 u31 31),Z5743,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u40 Z2046 40),Z7279,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z2995 u124 124),(R Z5084 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5295 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,Z6750,Z1149,Z1149⟩,⟨(R u109 Z2359 109),Z7519,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩,⟨⟨Z295,Z5441,Z295,Z295⟩,⟨(R u12 Z1419 12),Z6855,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2577 49),(R Z7683 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3873⟩,⟨⟨(R Z511 u76 76),Z5603,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u40 Z1824 40),Z7139,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2795,Z4799⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z5767 u103 103),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z2136,(R Z7320 u88 88),Z2136,Z2136⟩,(R u45 (R u29 Z3121 29) 45),Z5138⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5325 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1204,Z6772,Z1204,Z1204⟩,⟨(R u109 Z2412 109),Z7555,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨(R Z348 u103 103),Z5494,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1504 29),(R Z6889 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2616 113),Z7730,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4146⟩,⟨⟨(R Z561 u76 76),Z5648,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u98 Z1859 98),Z7187,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2840,Z4849⟩,⟨⟨Z934,(R (R Z5815 u60 60) u124 124),Z934,Z934⟩,⟨Z2191,Z7347,Z2191,Z2191⟩,(R Z3234 u31 31),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5372 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1221,Z6805,Z1221,Z1221⟩,⟨(R u49 Z2495 49),Z7584,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3689⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z5534 u103 103),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u16 Z1626 16),Z7055,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7833,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u12 Z580 12),(R (R Z5702 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1974 u104 104),(R Z7234 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2871,(R (R Z4895 u60 60) u124 124)⟩,⟨⟨Z994,(R (R Z5857 u60 60) u124 124),Z994,Z994⟩,⟨Z2240,Z7386,Z2240,Z2240⟩,(R Z3285 u60 60),Z5213⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5265 u60 60) u124 124),Z35,Z35⟩,⟨Z1107,(R Z6719 u88 88),Z1107,Z1107⟩,⟨(R u109 Z2318 109),(R Z7505 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3368⟩,⟨⟨Z283,(R Z5417 u84 84),Z283,Z283⟩,⟨(R Z1383 u31 31),Z6832,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2549 113),(R Z7656 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨(R u12 Z475 12),(R (R Z5574 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1791,Z7100,Z1791,Z1791⟩,Z2774,(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R u16 Z779 16),(R (R Z5747 u60 60) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u40 Z2053 40),Z7288,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3018,Z5103⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5305,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,Z6755,Z1160,Z1160⟩,⟨(R u109 Z2363 109),Z7535,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨Z308,Z5460,Z308,Z308⟩,⟨(R u12 Z1427 12),Z6867,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2588 49),Z7701,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3880⟩,⟨⟨(R u12 Z521 12),Z5620,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1828,Z7155,Z1828,Z1828⟩,Z2810,Z4814⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5781,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2166,Z7330,Z2166,Z2166⟩,Z3171,Z5144⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5336 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,Z6776,Z1208,Z1208⟩,⟨(R u40 (R u16 Z2453 16) 40),Z7562,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3593⟩,⟨⟨(R Z352 u103 103),Z5502,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z6948,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2647,Z7782,Z2647,Z2647⟩,Z4210⟩,⟨⟨(R u12 Z567 12),Z5659,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u45 Z1873 45),Z7208,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2847,(R (R Z4856 u60 60) u124 124)⟩,⟨⟨Z960,(R (R (R Z5825 u60 60) u103 103) u124 124),Z960,Z960⟩,⟨Z2209,Z7351,Z2209,Z2209⟩,(R u95 Z3246 95),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5388 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u29 Z1267 29),Z6811,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u113 Z2507 113),Z7599,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3710⟩,⟨⟨(R u40 Z372 40),Z5541,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7061,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),Z7843,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4534⟩,⟨⟨(R u12 Z585 12),(R Z5717 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u40 Z1984 40),Z7242,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R (R Z2890 u88 88) u104 104),(R Z5057 u84 84)⟩,⟨⟨Z998,(R (R Z5863 u60 60) u124 124),Z998,Z998⟩,⟨(R u12 Z2249 12),Z7390,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3300,(R (R Z5219 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5232 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z5868,Z1003,Z1003⟩,⟨Z2269,Z7490,Z2269,Z2269⟩,(R Z3312 u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z5403 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z6817,Z1348,Z1348⟩,⟨(R u113 Z2514 113),Z7622,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5556 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u98 Z1756 98),(R Z7083 u88 88),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2749,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z5731 u103 103),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R u40 Z2033 40),Z7259,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u113 Z2927 113),(R Z5065 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5280,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z6734,Z1140,Z1140⟩,⟨(R u45 Z2334 45),(R Z7510 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3422⟩,⟨⟨Z288,Z5426,Z288,Z288⟩,⟨Z1395,Z6837,Z1395,Z1395⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7673 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3830⟩,⟨⟨Z502,Z5580,Z502,Z502⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7112 u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2781,(R Z4784 u84 84)⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5752,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u109 Z2110 109),Z7311,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3046 u124 124),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5311 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u31 31),Z6761,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u45 Z2394 45),Z7547,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3545⟩,⟨⟨Z324,(R (R Z5470 u60 60) u124 124),Z324,Z324⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6873,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2603 113),Z7714,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩,⟨⟨Z551,(R (R Z5635 u60 60) u124 124),Z551,Z551⟩,⟨(R u98 Z1846 98),Z7177,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2831,(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z906,(R (R Z5787 u60 60) u124 124),Z906,Z906⟩,⟨(R u98 Z2177 98),(R Z7338 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3198,(R Z5157 u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z5358 u84 84),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1213,Z6795,Z1213,Z1213⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7573 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3619⟩,⟨⟨Z359,(R (R Z5518 u60 60) u124 124),Z359,Z359⟩,⟨(R u95 (R u93 Z1591 93) 95),Z6987,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R Z2654 u60 60),Z7788,(R Z2654 u60 60),(R Z2654 u60 60)⟩,(R Z4294 u84 84)⟩,⟨⟨(R u12 Z573 12),(R (R Z5677 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u40 Z1940 40),Z7216,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u40 Z2854 40),(R (R Z4873 u60 60) u124 124)⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5832 u60 60) u103 103) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2222,Z7369,Z2222,Z2222⟩,Z3272,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5247,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1007,(R (R Z5872 u60 60) u124 124),Z1007,Z1007⟩,⟨(R (R Z2291 u76 76) u124 124),Z7496,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3333⟩,⟨⟨Z263,(R Z5410 u84 84),Z263,Z263⟩,⟨(R (R Z1355 u89 89) u94 94),(R Z6823 u88 88),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7637 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3767⟩,⟨⟨(R u65 Z434 65),(R Z5562 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7089,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2762,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z5739,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u40 Z2040 40),Z7272,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2991,(R Z5075 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5288 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),Z6742,(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u109 Z2356 109),Z7516,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨Z292,Z5438,Z292,Z292⟩,⟨Z1413,Z6851,Z1413,Z1413⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7679 u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3861⟩,⟨⟨(R Z507 u76 76),Z5593,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7121,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2785,(R Z4788 u84 84)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z5763 u103 103),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u109 Z2122 109),Z7317,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3050 u124 124),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5322 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z6767 u88 88),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u45 Z2398 45),Z7551,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3564⟩,⟨⟨Z331,(R Z5484 u103 103),Z331,Z331⟩,⟨(R u29 Z1470 29),Z6877,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2613 113),Z7720,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4034⟩,⟨⟨Z558,Z5645,Z558,Z558⟩,⟨Z1853,Z7184,Z1853,Z1853⟩,(R Z2837 u103 103),Z4838⟩,⟨⟨(R Z931 u84 84),(R (R Z5808 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u98 Z2182 98),(R Z7342 u88 88),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R Z3209 u94 94) u125 125),(R (R (R Z5169 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5369 u84 84),Z164,Z164⟩,⟨Z1218,Z6801,Z1218,Z1218⟩,⟨(R (R Z2487 u80 80) u104 104),Z7579,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3647⟩,⟨⟨(R u16 Z364 16),Z5526,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z7039,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R Z2677 u84 84),Z7821,(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z4390 u103 103)⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z5695 u60 60) u124 124),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u98 Z1967 98),(R Z7229 u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u40 Z2860 40),(R Z4882 u103 103)⟩,⟨⟨Z991,(R (R Z5844 u60 60) u124 124),Z991,Z991⟩,⟨Z2237,Z7381,Z2237,Z2237⟩,Z3279,(R Z5202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5259,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z6681,Z1095,Z1095⟩,⟨(R u109 Z2313 109),Z7500,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3353⟩,⟨⟨Z277,(R Z5414 u84 84),Z277,Z277⟩,⟨Z1360,(R Z6827 u88 88),Z1360,Z1360⟩,⟨(R u49 Z2526 49),(R Z7642 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3799⟩,⟨⟨Z459,Z5568,Z459,Z459⟩,⟨Z1786,Z7093,Z1786,Z1786⟩,Z2770,(R Z4760 u103 103)⟩,⟨⟨(R u95 Z767 95),(R (R Z5744 u60 60) u124 124),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u40 Z2049 40),Z7280,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z2996 u124 124),(R (R (R Z5085 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5299,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1154,Z6751,Z1154,Z1154⟩,⟨(R u109 Z2360 109),Z7532,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3500⟩,⟨⟨Z296,Z5444,Z296,Z296⟩,⟨(R u12 Z1421 12),Z6863,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2578 49),(R Z7684 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3874⟩,⟨⟨Z512,(R (R Z5605 u60 60) u124 124),Z512,Z512⟩,⟨(R u40 Z1825 40),Z7143,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2796,Z4802⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5774,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z2152,Z7323,Z2152,Z2152⟩,Z3158,Z5139⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5329 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1205,Z6773,Z1205,Z1205⟩,⟨(R u109 Z2421 109),Z7556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3578⟩,⟨⟨(R Z349 u103 103),(R (R Z5496 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1505 29),Z6921,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),Z7776,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R Z562 u76 76),(R (R Z5650 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 Z1860 98),(R Z7203 u88 88),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u40 Z2843 40),(R Z4851 u103 103)⟩,⟨⟨Z936,(R Z5819 u103 103),Z936,Z936⟩,⟨Z2197,Z7348,Z2197,Z2197⟩,(R Z3235 u31 31),Z5179⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5374 u84 84) u103 103),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1224,(R Z6806 u88 88),Z1224,Z1224⟩,⟨(R u49 Z2496 49),Z7585,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3691⟩,⟨⟨(R u40 Z369 40),Z5537,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1628 u31 31),(R Z7056 u88 88),(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u49 Z2682 49),Z7835,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4414⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z5705 u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u40 Z1978 40),(R Z7235 u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z2877,(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z995,Z5859,Z995,Z995⟩,⟨Z2241,Z7387,Z2241,Z2241⟩,Z3292,(R Z5214 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z6720,Z1108,Z1108⟩,⟨(R u109 Z2319 109),(R Z7506 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3373⟩,⟨⟨Z284,Z5418,Z284,Z284⟩,⟨(R Z1385 u31 31),Z6833,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u113 Z2550 113),(R Z7658 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3818⟩,⟨⟨Z478,Z5576,Z478,Z478⟩,⟨Z1799,Z7101,Z1799,Z1799⟩,Z2775,Z4772⟩,⟨⟨(R u16 Z780 16),Z5748,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u40 Z2054 40),Z7290,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R Z3022 u60 60),(R Z5107 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5307 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z6757,Z1167,Z1167⟩,⟨(R u109 Z2364 109),Z7536,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3527⟩,⟨⟨Z309,(R (R Z5461 u60 60) u124 124),Z309,Z309⟩,⟨(R u12 Z1430 12),Z6869,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2589 49),Z7702,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3881⟩,⟨⟨(R u12 Z522 12),Z5621,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u40 Z1835 40),Z7156,(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2812,Z4815⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z2170 98),(R Z7332 u88 88),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3181,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5345 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,Z6777,Z1209,Z1209⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z7567 u88 88),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,Z3595⟩,⟨⟨Z353,(R (R Z5503 u60 60) u124 124),Z353,Z353⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z6971 u88 88),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R Z2649 u60 60),Z7783,(R Z2649 u60 60),(R Z2649 u60 60)⟩,(R Z4222 u103 103)⟩,⟨⟨(R u12 Z569 12),(R (R Z5660 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u109 Z1905 109),Z7209,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u40 Z2848 40),Z4858⟩,⟨⟨Z962,(R Z5827 u103 103),Z962,Z962⟩,⟨Z2212,Z7352,Z2212,Z2212⟩,Z3264,(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1307,Z6812,Z1307,Z1307⟩,⟨(R u113 Z2508 113),Z7612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z5543 u103 103),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u98 Z1749 98),Z7064,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2719 113),Z7844,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5722 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u40 Z1987 40),Z7243,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R (R Z2891 u88 88) u104 104),Z5060⟩,⟨⟨Z999,Z5864,Z999,Z999⟩,⟨(R u12 Z2251 12),Z7391,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3304,Z5220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20926 ok20926)
