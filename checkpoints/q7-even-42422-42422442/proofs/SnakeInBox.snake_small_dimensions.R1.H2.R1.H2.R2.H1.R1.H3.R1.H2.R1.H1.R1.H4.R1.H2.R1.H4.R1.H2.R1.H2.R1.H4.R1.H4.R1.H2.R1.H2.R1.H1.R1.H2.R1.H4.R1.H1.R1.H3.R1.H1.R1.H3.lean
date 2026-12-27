import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 9002983966861419020308) (lf 57349)) (node (lf 6641602578041397330052) (lf 1135019264605519939) (lf 1062977068696698984) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 9297978763947629002798) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1071957876786708536) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188989885655097350) (lf 3375473) (lf 135247849455648) (lf 1188989885655097350)) (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 8265060179407863906358) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194347) (lf 828737101985218568) (lf 16175194347) (lf 16175194347))) (node (node (lf 46730922074117) (lf 878307491057238046) (lf 1107994370991112228) (lf 46730922074117)) (node (lf 9002839869819446395028) (lf 7084369466302363254814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352199) (lf 698139315229851656) (lf 14564352199) (lf 14564352199)) (node (lf 2023667) (lf 6789140486433576091660) (lf 2023667) (lf 2023667))) (node (node (lf 101715094462601) (lf 1135002771931029550) (lf 1107999865461932080) (lf 101715094462601)) (node (lf 1564851) (lf 1008918477992099916) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1062934734143586324) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 9002839848374808018958) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8707610882799672016918) (lf 1597579)) (node (lf 127005875364007) (lf 1080987063388209219) (lf 9076870055333542608976) (lf 127005875364007)) (node (lf 57730333745221) (lf 1135002771931119662) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582760) (lf 134153707413620) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 114362497499168) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 9298023787849274884120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078771784) (lf 918839882334961728) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856716849) (lf 882780298319101960) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 107214062026798) (lf 936839987327270950) (lf 954862087049461892)) (node (lf 101717107859607) (lf 918821190637289502) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1107970729612066824) (lf 6510288981) (lf 6510288981)) (node (lf 958569) (lf 8707691942095406694412) (lf 958569) (lf 958569))) (node (node (lf 1279055281669701644) (lf 1135006073083625524) (lf 1044943977549987896) (lf 1279055281669701644)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 8254783520) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 7969669061156398088212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 8560226081394077073430) (lf 11074084997)) (node (lf 1044928033423917192) (lf 7822131139562495524888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 9298023803242437673012) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429613) (lf 1108015261108060268) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448981879698046982) (lf 864780748853870616) (lf 1062977062656868384) (lf 9961448981879698046982)) (node (lf 7717969971) (lf 8855392002071987912728) (lf 7717969971) (lf 7717969971)) (node (lf 64327135158293) (lf 1135019264605519944) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 936857583271673864) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282175639) (lf 878297596391964716) (lf 8707800042780114944038) (lf 12282175639)) (node (lf 35737953558553) (lf 94569274867756) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 1098963530625744908) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 666610812324053006) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 104464276209806) (lf 954868685058244672) (lf 9003083065844430651448) (lf 104464276209806)) (node (lf 12953575607) (lf 8855301941074556616748) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 108862658273316) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 738671705970737172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 91262686642208) (lf 9597689991)) (node (lf 26941055082509) (lf 7822194189957278826520) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 9298113875234985246772) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091597) (lf 891794099206782984) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13959807116) (lf 1080947480969371672) (lf 972867685371478052) (lf 13959807116)) (node (lf 93089501971846011145191444) (lf 7527046288075924013086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237829) (lf 9298167931624653324364) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852433461) (lf 639588116121894924) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188949) (lf 1135001675037114412) (lf 1062957271447273520) (lf 31338296188949)) (node (lf 106115288604825) (lf 1008905283852566580) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 1107970730014720014) (lf 8389402717) (lf 8389402717)) (node (lf 8389402689) (lf 738668407435853838) (lf 8389402689) (lf 8389402689))) (node (node (lf 1466531) (lf 13086867528) (lf 8781623064364780814404) (lf 1466531)) (node (lf 4362477601) (lf 9298113870836938735660) (lf 4362477601) (lf 4362477601)) (node (lf 16443613413) (lf 1098969578946330662) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 8781478922788425629716) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 9076861015148939018260) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 131948912164931) (lf 1071986466974711916) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 8265006131814288850990) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 972885279906660420) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778629) (lf 3506547) (lf 972878680487821344) (lf 10268778629)) (node (lf 26941189316623) (lf 7084369463003828371480) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1135007169977630774) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 972852292208558088) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 954849988058832926) (lf 8781587017975575740452) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564253847) (lf 747682759421771784) (lf 14564253847) (lf 14564253847)) (node (lf 2023607) (lf 9002749775282748817420) (lf 2023607) (lf 2023607))) (node (node (lf 119309428007061) (lf 98966985834548) (lf 1098997064119550000) (lf 119309428007061)) (node (lf 1466523) (lf 131952670539854) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 738675561106538518) (lf 6510288977) (lf 6510288977)) (node (lf 3178765) (lf 1044943974731415566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3375433) (lf 1044917583901753366) (lf 1089541)) (node (lf 101716168335525) (lf 1135030264486920288) (lf 9076843038133824847960) (lf 101716168335525)) (node (lf 48933703852041) (lf 9298167915131978907694) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167751181) (lf 878288798956634136) (lf 130855172161568) (lf 5167751181)) (node (lf 35737416622125) (lf 1080947480969412632) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948557) (lf 9298077853035035983936) (lf 16174948557) (lf 16174948557)) (node (lf 7584194641) (lf 1044909887320358920) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650327059) (lf 105564391891008) (lf 7674674288259443916838) (lf 30238650327059)) (node (lf 135801968418967) (lf 9298077834343338311710) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385241) (lf 85221546655756) (lf 5973385241) (lf 5973385241)) (node (lf 7852597305) (lf 1062958373106712588) (lf 7852597305) (lf 7852597305))) (node (node (lf 1279072875734794252) (lf 954863182198366262) (lf 1107994372333289528) (lf 1279072875734794252)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 13288824864) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 747678904554356756) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 8707908120375079010326) (lf 13221601413)) (node (lf 3154485291) (lf 774711505085366296) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1008905279020531764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 7969624018563054534664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 107212584845336) (lf 1108015258624950304) (lf 11745222795)) (node (lf 12282388627) (lf 9298239960631389061144) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1080980466318344264) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957392) (lf 1098987169857306632) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 6715326495144419672198) (lf 878307491996762156) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 1080958479844114476) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 85221680873486) (lf 1007691) (lf 1007691)) (node (lf 139104060407996) (lf 8707538820807587446798) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 35736342749209) (lf 1008911880586788928) (lf 1044943978355294276) (lf 35736342749209)) (node (lf 12819292335) (lf 1008900880974020652) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 747678905225494548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 1071947978161569824) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 6715398552731947221016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 864791188845625398) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 8781316786604770230280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 1135014318682636312) (lf 1107975676205858852) (lf 1543675923)) (node (lf 101716973740181) (lf 9297933719155262193694) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 1135023662652096590) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 9002650696090946486284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846101) (lf 878300895061114926) (lf 114362497499184) (lf 48932092846101)) (node (lf 864792845495894168) (lf 1008906383364194358) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761941) (lf 738671711003901972) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 9002749776382260445198) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923200854310916) (lf 131954482479176) (lf 9003074065242245660740) (lf 10773348923200854310916)) (node (lf 106115624304824) (lf 7084360467899201519662) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 13288824880) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 8560172037099036901396) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 972859988789952534) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1008922875703066708) (lf 8560262142076933308496) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 95662746697774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161865) (lf 1071964473856475204) (lf 7584161865) (lf 7584161865))) (node (node (lf 756688309476966532) (lf 3449251) (lf 1107986671322202144) (lf 756688309476966532)) (node (lf 34637770711055) (lf 8855256894083166552088) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 9298167919530025418806) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211053) (lf 1107960283042938888) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516071190661) (lf 1080953531370700830) (lf 9002983975657512042532) (lf 99516071190661)) (node (lf 34638307581975) (lf 8855301933377975222302) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577618071) (lf 882790748243132424) (lf 16577618071) (lf 16577618071)) (node (lf 7986913369) (lf 882782497342357516) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667668) (lf 98961281540148) (lf 1071986461069115440) (lf 972878684850667668)) (node (lf 4362575925) (lf 1080987067146436704) (lf 4362575925) (lf 4362575925)) (node (lf 123709890961617) (lf 108862054252566) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424531) (lf 9002947934765865107470) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 8560172038198548529174) (lf 4630585349)) (node (lf 128105521160359) (lf 756691609017630744) (lf 9076897081329353392216) (lf 128105521160359)) (node (lf 12101532535098593320968) (lf 7527091336166825705524) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1071986469458493610) (lf 1044953871208480856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11610988677) (lf 774702703288090648) (lf 1044949469739221024) (lf 11610988677)) (node (lf 1369129474381430828) (lf 8265060162915189489688) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7718215763) (lf 1135012667535769664) (lf 7718215763) (lf 7718215763)) (node (lf 7584161841) (lf 1107960283043069960) (lf 7584161841) (lf 7584161841))) (node (node (lf 10256632912558071889926) (lf 112163273637964) (lf 8707745999584586399782) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 8265096195010743402526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 828747552983023628) (lf 15101272277) (lf 15101272277)) (node (lf 729145) (lf 8707800028486463782924) (lf 729145) (lf 729145))) (node (node (lf 10551960966121102950414) (lf 105564055601216) (lf 9002947957855609290808) (lf 10551960966121102950414)) (node (lf 1135012671898681516) (lf 8264961094718503436332) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 129752774836256) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 108861583523860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 9076861016248450646038) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 864783497632940056) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 8265060178308352278580) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 639585917098639368) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 107212584894488) (lf 891803996690628644) (lf 783713206178758790)) (node (lf 31339638579237) (lf 92369580523550) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 1135039055815114824) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 8707800026287440527368) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 918841537910636588) (lf 1044936275599491120) (lf 31337759301653)) (node (lf 101717107974313) (lf 918829992770109486) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 78073580355598) (lf 1810587) (lf 1810587)) (node (lf 16510730430) (lf 78068547059726) (lf 16510730430) (lf 16510730430))) (node (node (lf 6509830169) (lf 1080969471201927232) (lf 1107994373138595908) (lf 6509830169)) (node (lf 1564847) (lf 8265060173910305767468) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 91269867372582) (lf 7315693605) (lf 7315693605)) (node (lf 3260711) (lf 936830091722620948) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 107756703318048) (lf 13355901063)) (node (lf 130303739076749) (lf 8264925054926368129048) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8265006136212335362102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 675614714117668872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 774706001822973982) (lf 891820489365291044) (lf 12013723795)) (node (lf 134702859493557) (lf 8855220868584682405918) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007206549) (lf 8855446078252865290324) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980628) (lf 738667307118886924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846089) (lf 878307492130979886) (lf 130855172161584) (lf 48932092846089)) (node (lf 516147) (lf 1080969474960392256) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 828747553519894548) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 882783596853985294) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 112161125417036) (lf 1062963874557165648) (lf 95119098552453)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 129752774836272) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 972886381096009748) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1107967979624333334) (lf 1335431)) (node (lf 96218610196615) (lf 1135023665269669972) (lf 8781713142954398154832) (lf 96218610196615)) (node (lf 126457193447558) (lf 7822338317239982850094) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957033582820) (lf 118760544624728) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624254603) (lf 3391869) (lf 1044942872669356064) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 864774696573861912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 954868679756546112) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8707601867903835865096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 1135014319085289502) (lf 9076861023945032040484) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 954849988058873886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254427451542) (lf 1044920334828765192) (lf 135254427451542) (lf 135254427451542)) (node (lf 974905) (lf 1098955282677366796) (lf 974905) (lf 974905))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 7674728341350577111096) (lf 1269907)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 15101296848) (lf 1071941933532561430) (lf 15101296848) (lf 15101296848)) (node (lf 3277079) (lf 9076870019049658892302) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 972886381230227478) (lf 4630683653)) (node (lf 128104447385737) (lf 7084261376612771282968) (lf 9003083094431732973676) (lf 128104447385737)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 59930564993069) (lf 1071984265065775208) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918828891447050372) (lf 810737553325326360) (lf 1044953867785797664) (lf 918828891447050372)) (node (lf 1369155863667154988) (lf 1008889885857792024) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1990867) (lf 8855446067257749012544) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 7674728314962298044424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 123158389915744) (lf 1062958374851543078) (lf 87421443301511)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 123159866671256) (lf 972862741059141644) (lf 123159866671256) (lf 123159866671256)) (node (lf 1007731) (lf 8707908114877520871436) (lf 1007731) (lf 1007731))) (node (node (lf 105014031999119) (lf 918839882200670272) (lf 9003056044246666379320) (lf 105014031999119)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1062930883167911956) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 972867685371379744) (lf 2617319431)) (node (lf 26941055131685) (lf 7084324427007554584600) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1008905279020580916) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 5534689829625983565832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026907785) (lf 1008895936929988632) (lf 828752495148138532) (lf 14026907785)) (node (lf 31339638464533) (lf 6420241643651337650206) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 8265096220299510841420) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 48930482233367) (lf 1008900880973979692) (lf 108864805044272) (lf 48930482233367)) (node (lf 101717107875993) (lf 1135002774884286510) (lf 101717107875993) (lf 101717107875993)) (node (lf 120960373571738) (lf 972862741193359374) (lf 120960373571738) (lf 120960373571738)) (node (lf 1024113) (lf 1062927584633028622) (lf 1024113) (lf 1024113))) (node (node (lf 319523) (lf 1135014321366990912) (lf 8781587035567761784900) (lf 319523)) (node (lf 4362592289) (lf 1080958476085739564) (lf 4362592289) (lf 4362592289)) (node (lf 15906709733) (lf 972868789379727398) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 891813891221684244) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188963496369373188) (lf 3309933) (lf 127550328537120) (lf 1188963496369373188)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 100060793208886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 7969669054559328321544) (lf 1957999) (lf 1957999))) (node (node (lf 3556941843) (lf 810737553727979550) (lf 972886382169751588) (lf 3556941843)) (node (lf 134702322458773) (lf 7822230222052832739358) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 10402881584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 936825693675978764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84628054252200188107194376) (lf 1008901984982138926) (lf 1044949469739221040) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 116559507521608) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 108862054236180) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 1062927584633159694) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 1008918473160097859) (lf 1044953874094162008) (lf 125905424130181)) (node (lf 1630403) (lf 819750794525327406) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 108864000450616) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 8560226080294565445652) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 8707908119275567382548) (lf 90117)) (node (lf 8412526040113757855906) (lf 1135019269370642508) (lf 1071984267951456360) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 864786790799114286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 108864805756996) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989885655097348) (lf 3457393) (lf 882806686598234144) (lf 1188989885655097348)) (node (lf 26941189349415) (lf 8264952076524132401176) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 8855355989767643299894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 882780298318970888) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 918821190502998046) (lf 7969930278730879074340) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 819741998432305182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577667283) (lf 698140414741495816) (lf 16577667283) (lf 16577667283)) (node (lf 16577880247) (lf 891802895568371724) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280507017) (lf 819754099167117364) (lf 1044953867785797680) (lf 119307280507017)) (node (lf 1564843) (lf 1080976072030158924) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 1071941933398343700) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 891820487888896014) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3227973) (lf 882787994900496406) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 8707908156658962727000) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 8265096203806836424750) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566376) (lf 135253219041398) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1155085) (lf 3539325) (lf 118760544075808) (lf 1155085)) (node (lf 1071952929991475342) (lf 918817891968155672) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 7822338327135587500096) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194665) (lf 108860778348552) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087250813060) (lf 98967322124340) (lf 1098969576328527910) (lf 954862087250813060)) (node (lf 135802102669479) (lf 7822338308443889827870) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 698136016963354636) (lf 53332287332377) (lf 53332287332377)) (node (lf 958553) (lf 936857583540109324) (lf 958553) (lf 958553))) (node (node (lf 1279072873855746060) (lf 864791194952532022) (lf 1062958376059502648) (lf 1279072873855746060)) (node (lf 1024061) (lf 7822230229749414133804) (lf 1024061) (lf 1024061)) (node (lf 843843) (lf 101165472088096) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 8559964871516177481748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 8707800033984021921814) (lf 13221568645)) (node (lf 1044936279962468488) (lf 8264852997332330070040) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 918833285130944564) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1108015258960576620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863866925062) (lf 864774695835664408) (lf 1099005860212703264) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 9298113859841822457880) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 131948912164936) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 972886380290703368) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546515) (lf 810742501865848876) (lf 8707836071577133973542) (lf 10671546515)) (node (lf 4362543159) (lf 918828893258481708) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 1107970729880502284) (lf 1007711) (lf 1007711)) (node (lf 139104597410012) (lf 9002677718788222386190) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2214846489) (lf 954868679756505152) (lf 9076897063737167347768) (lf 2214846489)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 936838892849070116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7674584206371291693076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 828753594659684384) (lf 10134560903)) (node (lf 59926672416805) (lf 8264916047727113371672) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 8855446060660679245876) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 7969660047360073564168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13959807112) (lf 1080971123154092056) (lf 1044925280483147812) (lf 13959807112)) (node (lf 93091568025198314593337380) (lf 7822194193255813709854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 9298239989218691383372) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329169461) (lf 7231763265011608305676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48930482233365) (lf 1135001672419401772) (lf 1071964470836232240) (lf 48930482233365)) (node (lf 864792845495992488) (lf 1080962877890625588) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 794717) (lf 698140415546802196) (lf 794717) (lf 794717)) (node (lf 925793) (lf 7674584203072756809742) (lf 925793) (lf 925793))) (node (node (lf 1351717) (lf 116561319460936) (lf 9002983993249698086980) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 8855446056262632734764) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 1107976778201088038) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 9002839851673342902292) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 828744798566613014) (lf 1106053)) (node (lf 1368103) (lf 131954482479182) (lf 1099008064738984044) (lf 1368103)) (node (lf 117111747289221) (lf 8855301942174068244526) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520453) (lf 3252619) (lf 1044936275599491104) (lf 11342520453)) (node (lf 61026184060967) (lf 7527091320773662916632) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 8265096208204882935862) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 1044909887320227848) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516071190675) (lf 1008895937332641822) (lf 9002947946860493013028) (lf 99516071190675)) (node (lf 31339772698647) (lf 864777995108745246) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577667223) (lf 85221278351368) (lf 16577667223) (lf 16577667223)) (node (lf 16577781943) (lf 747674507178983436) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007049) (lf 107214463893556) (lf 1062977062656868400) (lf 119309428007049)) (node (lf 1400987) (lf 138549740404814) (lf 1400987) (lf 1400987)) (node (lf 53332287299617) (lf 747682760361295894) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 1062958373240930318) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3408201) (lf 8560117995003019984918) (lf 872488965)) (node (lf 92919941079177) (lf 1135039058432458864) (lf 8781713147352444665944) (lf 92919941079177)) (node (lf 57729796874249) (lf 9298239972726016966702) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1071971070926241872) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 92369916723224) (lf 134153707094048) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 1134990677303164952) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 954868679756595264) (lf 16175079633) (lf 16175079633)) (node (lf 7584194609) (lf 1062924286098276360) (lf 7584194609) (lf 7584194609))) (node (node (lf 30238650327047) (lf 107215269986368) (lf 9002839861568947552294) (lf 30238650327047)) (node (lf 135801968320663) (lf 954849988058923038) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 738675560435449868) (lf 6510288969) (lf 6510288969)) (node (lf 7852466233) (lf 1098987170125742092) (lf 7852466233) (lf 7852466233))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 8560226100085774745656) (lf 1302559)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 114359611818016) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 81367081943060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 8781695096670051434518) (lf 11074183301)) (node (lf 11745468587) (lf 783718704340123672) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1080962874132201524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630434348) (lf 8707493781512778776584) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10671480967) (lf 918823944382414872) (lf 1108016358136594464) (lf 10671480967)) (node (lf 16308953267) (lf 774711505488019486) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 1135023662652096584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506990739664) (lf 1107994369112064008) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1253401) (lf 94568939323436) (lf 882806686598234160) (lf 1253401)) (node (lf 3825639449) (lf 1135001675372658732) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844770111562) (lf 738675560569667598) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1139544861982818492) (lf 8781325797102559870990) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 53328528793625) (lf 1008911876090257472) (lf 1062958376864809028) (lf 53328528793625)) (node (lf 12819292319) (lf 1080958476085690412) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 1071946881670430756) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 8707610881700160389140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 1098969576328445984) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 7084333434206809341976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 7527136373262611120182) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 9002677715489687502856) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10109185075051545919507) (lf 92369916772382) (lf 891813892295426084) (lf 10109185075051545919507)) (node (lf 134702322573477) (lf 7084333437505344225310) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 1080987063388209230) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 666609712812425228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338296188937) (lf 819750800632234030) (lf 118760544075824) (lf 31338296188937)) (node (lf 864792845361676440) (lf 918839888374759488) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369933) (lf 747682760227078164) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 747675606690611214) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 138549404860488) (lf 9076861041537218084932) (lf 10773348927598900822020)) (node (lf 12953567420) (lf 810743595270570030) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 114359611818032) (lf 15369543845) (lf 15369543845)) (node (lf 3522863) (lf 8707745989688981749780) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1044917583901622294) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1008922871206674499) (lf 8707836094666878156880) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 1008901980485648430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 1098986071620747332) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739467) (lf 3187075) (lf 108864805044256) (lf 1006739467)) (node (lf 61026049777679) (lf 9297978751853001097240) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 9298239977124063477814) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 738665108900970504) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 1080971123556745246) (lf 8707908128071660404772) (lf 117108257235077)) (node (lf 65424633159703) (lf 9298023791147809767454) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577519767) (lf 108862054137864) (lf 16577519767) (lf 16577519767)) (node (lf 7986913337) (lf 108861046784012) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850667656) (lf 954862087988478004) (lf 1108015258624950320) (lf 972878684850667656)) (node (lf 4362575917) (lf 1135030262674980960) (lf 4362575917) (lf 4362575917)) (node (lf 123709823844560) (lf 936833944711200790) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195157) (lf 8707836058382994440206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 8707745990788493377558) (lf 2483134469)) (node (lf 128104447402121) (lf 6346391613663047041048) (lf 8781713156148537688168) (lf 128104447402121)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1062968269717995608) (lf 1941613) (lf 1941613))) (node (node (lf 13758472325) (lf 878296495538143256) (lf 1062963868517138464) (lf 13758472325)) (node (lf 11216124835161333678124) (lf 8855355973274968883224) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1745107) (lf 8265096213702441074752) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 891813890416377864) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256632915856673923078) (lf 116559508168788) (lf 936857585284939814) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 8855392005370522796062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 882790748511567884) (lf 14564368537) (lf 14564368537)) (node (lf 7047159865) (lf 8781587004781436207116) (lf 7047159865) (lf 7047159865))) (node (node (lf 10551960982613844549654) (lf 105557948653632) (lf 8560262128882793775160) (lf 10551960982613844549654)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 130852286480416) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 936830091722489876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3359067) (lf 90163174998048) (lf 1105927)) (node (lf 15772016811) (lf 1008898685709058072) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 8855355988668131672116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 7969633025762309292040) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722761) (lf 954852741401444376) (lf 7674593222366639472676) (lf 9597722761)) (node (lf 31339638579221) (lf 1008898686111711262) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 1008918473160114252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 8781587002582412951560) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 94568939372588) (lf 1062950674377408560) (lf 48929945346069)) (node (lf 101717107974297) (lf 95668786544686) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 2015422) (lf 828740400520101902) (lf 2015422) (lf 2015422))) (node (node (lf 6510092321) (lf 1080971125838446656) (lf 7969930296323065118788) (lf 6510092321)) (node (lf 1564831) (lf 8855355984270085161004) (lf 1564831) (lf 1564831)) (node (lf 7852564549) (lf 882796796832153638) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 1044916484390125588) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13287948320) (lf 13356032135)) (node (lf 130304812884109) (lf 8855220865286147522584) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 8855301946572114755638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 6789077433839769534472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161207443) (lf 878296495940796446) (lf 7674728330355460833316) (lf 14161207443)) (node (lf 101716973625493) (lf 9297942726354516951070) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 9298167936022699835476) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 76969035431948) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84628054252200188107210772) (lf 95668450951214) (lf 134153707094064) (lf 84628054252200188107210772)) (node (lf 417835) (lf 1135012670488936512) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 828743703551475732) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 108861181001742) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 112163272900684) (lf 1071971073811923024) (lf 125905692598437)) (node (lf 614467) (lf 8855247898978539700270) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 130852286480432) (lf 7986815079) (lf 7986815079)) (node (lf 3309873) (lf 1044943975134068756) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 738672805482364950) (lf 1597575)) (node (lf 127005338443943) (lf 1135023662652096579) (lf 9003074071839315427408) (lf 127005338443943)) (node (lf 48933703852101) (lf 8265060175009817395246) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461608) (lf 127556637646952) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 3416479) (lf 1062957271447273504) (lf 11476787339)) (node (lf 131403384971407) (lf 7822284261949826400280) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 1008911876090298432) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 9002749773083725561864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954846693886673028) (lf 94569275613228) (lf 9003083054849314373668) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 1008893184392626206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135254427353238) (lf 1062934733338279944) (lf 135254427353238) (lf 135254427353238)) (node (lf 7986815065) (lf 7231952416195958210572) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 8707746009480191049784) (lf 1269899)) (node (lf 499765) (lf 8264925065921484406828) (lf 499765) (lf 499765)) (node (lf 15101264080) (lf 90170355646496) (lf 15101264080) (lf 15101264080)) (node (lf 3375385) (lf 675621310113693716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 1044943975268286486) (lf 4630814725)) (node (lf 128105521160329) (lf 711652308840333336) (lf 9076870070726705397868) (lf 128105521160329)) (node (lf 15772246155) (lf 7822284277342989189172) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 1099005862830047336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 810731500307120152) (lf 1062968266563715104) (lf 1171471)) (node (lf 1466419) (lf 1080947480969461784) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 9298167925027583557696) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 7969876220142187741192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985504407) (lf 131952670957680) (lf 1098987171870572582) (lf 100615985504407)) (node (lf 35737953558581) (lf 9298239963929923944478) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1044920335097200652) (lf 778333) (lf 778333)) (node (lf 1007723) (lf 9003056020057410568204) (lf 1007723) (lf 1007723))) (node (node (lf 855771350710796430) (lf 918841539252813888) (lf 9076843020541638803512) (lf 855771350710796430)) (node (lf 4228309039) (lf 864785691690139692) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 90170355744804) (lf 1925315) (lf 1925315)) (node (lf 3178785) (lf 1071938082556870676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1062939679260966944) (lf 1543626759)) (node (lf 26941055131661) (lf 774702703623634968) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1080962874132250676) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 666607513789169672) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9530605704) (lf 1008889885857701912) (lf 882795691481890852) (lf 9530605704)) (node (lf 64325255864357) (lf 6641602572536254922782) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 8855392030659290234956) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679253) (lf 8781713103371979554824) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759301641) (lf 1008913530458210348) (lf 936856480001851440) (lf 31337759301641)) (node (lf 106115288703145) (lf 864790095776448564) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 1044920335231418382) (lf 1810525) (lf 1810525)) (node (lf 1024097) (lf 1071934784021987342) (lf 1024097) (lf 1024097))) (node (node (lf 1351843) (lf 112155286896707) (lf 9002947964452679057476) (lf 1351843)) (node (lf 35737953509409) (lf 1135001672419491884) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443580645) (lf 1044926383417786406) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 7969822183543728963604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143286557491204) (lf 3162479) (lf 129749620228128) (lf 9740205143286557491204)) (node (lf 1062952877763674252) (lf 810731500642664472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 1008906378532159542) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 8559964864919107715080) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704425491) (lf 819744752982736926) (lf 1044943976207810596) (lf 5704425491)) (node (lf 6936804533563976614036) (lf 8264952079822667284510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 107762542403652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041811574325428) (lf 1062926485121400844) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84122774184073) (lf 1008901980485607470) (lf 1062963868517138480) (lf 84122774184073)) (node (lf 1548467) (lf 123156577386568) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 936833944576983060) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 1098956382188994574) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 1008918479804039244) (lf 1062968272603676760) (lf 99517413499013)) (node (lf 1663171) (lf 7527091332868290822190) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 936849887965347896) (lf 16040927463) (lf 16040927463)) (node (lf 3473717) (lf 8707800032884510294036) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 9003056024455457079316) (lf 155653)) (node (lf 8412490009117514285188) (lf 116553870327875) (lf 1099005865715728488) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 7527136368864564609070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 936856485035114564) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778631) (lf 3482023) (lf 108863999639584) (lf 10268778631)) (node (lf 26941189349391) (lf 8855247886883911794712) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879339945998) (lf 9298077847537477845046) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 108860778217480) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704425477) (lf 918841536971112478) (lf 8560226089090658467876) (lf 5704425477)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352151) (lf 85221278220296) (lf 14564352151) (lf 14564352151)) (node (lf 2023655) (lf 7674584201973245181964) (lf 2023655) (lf 2023655))) (node (node (lf 119309428007063) (lf 864790095440904244) (lf 1062968266563715120) (lf 119309428007063)) (node (lf 1564827) (lf 1135019267558703180) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1098963531162615828) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 7674728318260832927758) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293509) (lf 936831191234248726) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1135030262339436640) (lf 8781695132953935151192) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 8855392014166615818286) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 972891879123910736) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020005387) (lf 3383707) (lf 127556637229088) (lf 3020005387)) (node (lf 1071961176664260750) (lf 954846689523990552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353741) (lf 8265060184905422045248) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 936823494652854280) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 100066833752118) (lf 1107976775717486630) (lf 1237015)) (node (lf 135802102669463) (lf 8265060166213724373022) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 698139315498287116) (lf 5973385289) (lf 5973385289)) (node (lf 958521) (lf 972886380559138828) (lf 958521) (lf 958521))) (node (node (lf 1279072875734892564) (lf 864791188510081078) (lf 1071965575314260024) (lf 1279072875734892564)) (node (lf 12953559221) (lf 8264952087519248678956) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 101163324604448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8707538824106122330132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 9002947939163911618582) (lf 10000375941)) (node (lf 1044936279962452104) (lf 8855148807692109463576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 98961281581108) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1108016360619688046) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961593105864873598982) (lf 878307490654584856) (lf 1108013059601661984) (lf 9961593105864873598982)) (node (lf 12148170899) (lf 8855446045267516456984) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 138546787237960) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 1044943974328762376) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546503) (lf 819749701120606252) (lf 8707908129171172032550) (lf 10671546503)) (node (lf 3825655833) (lf 954857690277511212) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 698139315632504846) (lf 680011) (lf 680011)) (node (lf 139104597409980) (lf 6124994650483552600078) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 4362346527) (lf 954870336271843392) (lf 936857587298205764) (lf 4362346527)) (node (lf 12953575583) (lf 918828887084433452) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 972867689868099620) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8707601874500905631764) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 972868784883023904) (lf 11208302727)) (node (lf 59926672416781) (lf 8855211858086892765208) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 9298167918430513791028) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 8559955857719852957704) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13959790728) (lf 1134996726496591896) (lf 1071946878650023972) (lf 13959790728)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1008922871206674510) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576213) (lf 7969633027961332547596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 1098986069003108400) (lf 31337759285257)) (node (lf 864792845495992472) (lf 1135006073419169844) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820749) (lf 85222083526676) (lf 6241820749) (lf 6241820749)) (node (lf 925761) (lf 7969732108252646506510) (lf 925761) (lf 925761))) (node (node (lf 10773132750418740527108) (lf 123158389325896) (lf 8707908145663846449220) (lf 10773132750418740527108)) (node (lf 106115624304824) (lf 9298167914032467279916) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 101165472088112) (lf 15906676901) (lf 15906676901)) (node (lf 3440943) (lf 891820488291549204) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 882787994900365334) (lf 1138821)) (node (lf 30239724199943) (lf 138546787237955) (lf 1108015263993741420) (lf 30239724199943)) (node (lf 1026937276964839618) (lf 9298023799943902789678) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 1044942873944719428) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325701) (lf 3375481) (lf 1062950674377408544) (lf 92919001325701)) (node (lf 61026184060943) (lf 7822239225953552613400) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 9298113876334496874550) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1062924286098145288) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 1008893184392585246) (lf 9076734923155465437220) (lf 117108257235091)) (node (lf 30239992635415) (lf 7822284265248361283614) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577618119) (lf 74775045472264) (lf 16577618119) (lf 16577618119)) (node (lf 974965) (lf 9002758782482003574796) (lf 974965) (lf 974965))) (node (node (lf 828746454143238280) (lf 918833290969448500) (lf 1071984262045827120) (lf 828746454143238280)) (node (lf 855787295240175770) (lf 1008922876038611028) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288929) (lf 85222217875478) (lf 6510288929) (lf 6510288929)) (node (lf 3162383) (lf 1107994369514717198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 891820488425766934) (lf 1409359877)) (node (lf 128104447402149) (lf 1135039055815114819) (lf 9003074076237361938520) (lf 128104447402149)) (node (lf 57730333745161) (lf 7084369478396991160372) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 1098992668690514000) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 107213659242520) (lf 135253218738208) (lf 11610988683)) (node (lf 62126769446959) (lf 918817892102406168) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430988) (lf 1008911876090347584) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722499121) (lf 1071931485487235080) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84022336846697872777953286) (lf 13087604808) (lf 891820489499508774) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1008893184392675358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 747682759690207244) (lf 6510288921) (lf 6510288921)) (node (lf 860249) (lf 1107994369380499468) (lf 860249) (lf 860249))) (node (node (lf 18144022421519) (lf 1008906378532118582) (lf 8707800052675719594040) (lf 18144022421519)) (node (lf 16980091061) (lf 819749695013699628) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 118755510911008) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 828743699054985236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 9003056025554968707094) (lf 13221666949)) (node (lf 11611234443) (lf 810740302104395800) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1135006070465953844) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623227781164) (lf 6051171642093026263048) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11745222791) (lf 918817891968114712) (lf 1108019656671526944) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 783718704742776862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1080987063388209224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 7969930263337716285448) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143619768341) (lf 107213927022636) (lf 108863999639600) (lf 18143619768341)) (node (lf 4362543129) (lf 864786797241565230) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 747682759824424974) (lf 1810643) (lf 1810643)) (node (lf 16577847487) (lf 738668406630514702) (lf 16577847487) (lf 16577847487))) (node (node (lf 53330676293663) (lf 1008913531800387648) (lf 1071965576119566404) (lf 53330676293663)) (node (lf 1564855) (lf 1135001672419442732) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1098968479434702884) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 9002758786880050085908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 1107976775717404704) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 7527055291976643887128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 864791189248278582) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 675614713043927048) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 107213659291678) (lf 7674674287159932289060) (lf 10134659219)) (node (lf 103916265447589) (lf 783713201413275678) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 1135030259721961550) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 7231790286609372577804) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48930482233353) (lf 864786796906020910) (lf 127556637229104) (lf 48930482233353)) (node (lf 499763) (lf 954868685393788992) (lf 499763) (lf 499763)) (node (lf 761933) (lf 85222083657748) (lf 761933) (lf 761933)) (node (lf 3219847) (lf 7969741115451901263886) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 138546787188803) (lf 972891882009591888) (lf 88255274414894044026257412)) (node (lf 12953567416) (lf 7527082325669036064814) (lf 12953567416) (lf 12953567416)) (node (lf 9003074085041038983332) (lf 118757658394672) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 9002893894868871446548) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1062931982679539734) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1008922877850550356) (lf 8707908152260916215888) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 1080959575597318190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 1107993270875504708) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9814001136676590682123) (lf 3219847) (lf 936856480001851424) (lf 9814001136676590682123)) (node (lf 91276186993368266130636814) (lf 864774696171208728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 918839882200711232) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 891802895299936264) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 1134996726899245086) (lf 9003056033251550101540) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 918821190503039006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135254427451590) (lf 936833943771676680) (lf 135254427451590) (lf 135254427451590)) (node (lf 974953) (lf 936825693676109836) (lf 974953) (lf 974953))) (node (node (lf 972878684850651272) (lf 954862082686738484) (lf 1108016358136594480) (lf 972878684850651272)) (node (lf 532541) (lf 1135039058768003184) (lf 532541) (lf 532541)) (node (lf 123709823844560) (lf 1044920335768289302) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277077) (lf 8707908115977032499214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 9002893895968383074326) (lf 4630618117)) (node (lf 101716168319113) (lf 6420178589958019465240) (lf 9076861061328427384936) (lf 101716168319113)) (node (lf 5302231115) (lf 864790089333997620) (lf 5302231115) (lf 5302231115)) (node (lf 62129722712109) (lf 1071975468972752984) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13758734477) (lf 783715955561054232) (lf 1098992666072973344) (lf 13758734477)) (node (lf 1369155862660497452) (lf 9298077831044803428376) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16309199059) (lf 8855392024062220468288) (lf 16309199059) (lf 16309199059)) (node (lf 7583965233) (lf 7969822176946659196936) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421443301523) (lf 123156577935456) (lf 972886382303969318) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 9298113863140357341214) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 108862054170636) (lf 15101272217) (lf 15101272217)) (node (lf 13872483031964266987576) (lf 8560262104693537964044) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10551960982613844549646) (lf 107215269199936) (lf 9002983986652628320312) (lf 10551960982613844549646)) (node (lf 4362592311) (lf 9297978762848117375020) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 134150821412896) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 972858889278324756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 108862657298464) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1080956279747117080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 9298077846437966217268) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 8707502788712033533960) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026924173) (lf 954846689523949592) (lf 8707610890496253411364) (lf 14026924173)) (node (lf 29140480991253) (lf 1080956280149770270) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1080976068271784012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 8560262102494514708488) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619768329) (lf 107213927071788) (lf 1071957873766367280) (lf 18143619768329)) (node (lf 106115288719529) (lf 1008901985317683246) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 108862054187022) (lf 1728667) (lf 1728667)) (node (lf 1949886) (lf 108861180870670) (lf 1949886) (lf 1949886))) (node (node (lf 10625756967207516225560) (lf 1135012670153392192) (lf 8560226106682844512324) (lf 10625756967207516225560)) (node (lf 1581121) (lf 9298077842039919706156) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 108862792491046) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1062930883168043028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 114354578391072) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 9297942723055982067736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132620) (lf 9298023804341949300790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 7231799291609604079624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 783715955963707422) (lf 8560172045895129923620) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7084360459103108497438) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 9298239993616737894484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 882782497342226444) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252196339615170568) (lf 918841538044854318) (lf 135253218738224) (lf 84628054252196339615170568)) (node (lf 1007667) (lf 112161460944968) (lf 1007667) (lf 1007667)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 936826793187737614) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 954875276826345539) (lf 1098992671576195152) (lf 99517145063557)) (node (lf 680003) (lf 9297969756748374245422) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 134150821412912) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 1062958373643583508) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 7674584207470803320854) (lf 1204363)) (node (lf 127005875314855) (lf 1135023667417153620) (lf 9076861048134287851600) (lf 127005875314855)) (node (lf 57729796874309) (lf 8855355985369596788782) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 129755660902508) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3441021) (lf 1098986069003108384) (lf 13624270987)) (node (lf 131403384938639) (lf 8265006119719660945432) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540220488) (lf 1080969471201968192) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211025) (lf 747672308155727880) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087250813074) (lf 107213927809068) (lf 882796790993518630) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 1080950779504295966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254024700054) (lf 1071941932593037320) (lf 135254024700054) (lf 135254024700054)) (node (lf 7986815033) (lf 7674674273965792755724) (lf 7986815033) (lf 7986815033))) (node (node (lf 2214764557) (lf 1080962877555081268) (lf 936857586492899384) (lf 2214764557)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 91269867290656) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 6789077440436839301140) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1062958373777801238) (lf 9463472261)) (node (lf 828755251310133384) (lf 7526983234382605828120) (lf 9076897092324469669996) (lf 828755251310133384)) (node (lf 1053954476615417994) (lf 8265006135112823734324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1071986464089030764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750411) (lf 819744752580083736) (lf 1098997064119549984) (lf 25840603750411)) (node (lf 3691421747) (lf 1134990677303214104) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9298239982621621616704) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671562903) (lf 138549740724348) (lf 1107994371125329958) (lf 10671562903)) (node (lf 31339772813337) (lf 783720904437121068) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1062934733606715404) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 9003074034455920082956) (lf 2072701) (lf 2072701))) (node (node (lf 87421510402190) (lf 105558351306816) (lf 8781713129760258621496) (lf 87421510402190)) (node (lf 4228309023) (lf 7822284272944942678060) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283)) (node (lf 3244321) (lf 1098959680723746836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 1098968476816801824) (lf 2617368583)) (node (lf 24741897609229) (lf 7527046284777389129752) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8265096207105371308084) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 666607514862911496) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114358739894408) (lf 1008913529116033048) (lf 108862657396772) (lf 114358739894408)) (node (lf 64325255864341) (lf 7084324430306089467934) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 9298113888429124780108) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566549) (lf 9003074032256896827400) (lf 8389566549) (lf 8389566549))) (node (node (lf 48929945346057) (lf 1080958479508570156) (lf 972885277557686320) (lf 48929945346057)) (node (lf 106115288703129) (lf 98967321378868) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 1062934733740933134) (lf 6510321749) (lf 6510321749)) (node (lf 1024065) (lf 1107963581577822222) (lf 1024065) (lf 1024065))) (node (node (lf 1368227) (lf 112163272884296) (lf 8560262135479863541828) (lf 1368227)) (node (lf 4362543153) (lf 8265096202707324796972) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 1062940781927301158) (lf 15638241477) (lf 15638241477)) (node (lf 3506477) (lf 8560117993903508357140) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989884648439812) (lf 3244399) (lf 130849266073632) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 7527082313574408159256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407095882) (lf 1080963973643829302) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 13503521126143666995246) (lf 8707538817509052563464) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3556974613) (lf 864780749256523806) (lf 1062958374717325348) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 8855247890182446678046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 698134917183275016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1107962482066194444) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 1008913530592428078) (lf 1071971067906097200) (lf 101715094462613)) (node (lf 1548459) (lf 131952670539848) (lf 1548459) (lf 1548459)) (node (lf 1135030266232471756) (lf 972862741596012564) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 1107963581577953294) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 1080976068271767619) (lf 1071975471858434136) (lf 125906229502117)) (node (lf 1728707) (lf 819750794927980590) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1044936276874952760) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 9002947938064399990804) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155659) (lf 3522871) (lf 9003074038853966594068) (lf 155659)) (node (lf 8412526037914533249156) (lf 123151745400899) (lf 1108013064970485864) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 7822284274044454305838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 972885282054144068) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520455) (lf 3391859) (lf 936849882931986464) (lf 11342520455)) (node (lf 61026184060971) (lf 9297969744653746339864) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712209) (lf 1008906378532208694) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 936823494652723208) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704687637) (lf 107212987547678) (lf 8707800041680603316260) (lf 5704687637)) (node (lf 1499191) (lf 864777994706092062) (lf 1499191) (lf 1499191)) (node (lf 16577667271) (lf 738675560167014408) (lf 16577667271) (lf 16577667271)) (node (lf 16577781943) (lf 8707601870102859120652) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 864790088998453300) (lf 1071975465952673840) (lf 101715094446217)) (node (lf 1466539) (lf 123156577386574) (lf 1466539) (lf 1466539)) (node (lf 6510338081) (lf 85222217744406) (lf 6510338081) (lf 6510338081)) (node (lf 3391755) (lf 972886380693356558) (lf 3391755) (lf 3391755)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 972859988790083606) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1135030259721961539) (lf 9003056061838852423768) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 8855446057362144362542) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1044949473161969744) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 734173610880778264) (lf 129755660517408) (lf 3020005381)) (node (lf 1071961176664227982) (lf 1008889885857742872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206733) (lf 8855355995265201438784) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695729) (lf 972852292208689160) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650343447) (lf 107214598897718) (lf 891813892429643814) (lf 30238650343447)) (node (lf 100617327796375) (lf 8855355976573503766558) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 698140415009931276) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852597337) (lf 1044943974597197836) (lf 7852597337) (lf 7852597337))) (node (node (lf 1279072875734892556) (lf 107214598160438) (lf 1098987173078532152) (lf 1279072875734892556)) (node (lf 12953559213) (lf 8855247897879028072492) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 107762541953056) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 738671705165398036) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 8707836062781040951318) (lf 11074117765)) (node (lf 1400875) (lf 9297870665461944008728) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 954862082686779444) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 630578717843881992) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671480971) (lf 89620398800920) (lf 1099008059235991584) (lf 10671480971)) (node (lf 16308936883) (lf 9298167903037351002136) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1008922871206674504) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990160) (lf 1062958372838277128) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12282224791) (lf 864785697394393132) (lf 9003074048749571244070) (lf 12282224791)) (node (lf 35737953542169) (lf 1008900885806055468) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007699) (lf 698140415144149006) (lf 1007699) (lf 1007699)) (node (lf 139104597278908) (lf 7969669057857863204878) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 6509830175) (lf 1008911876090232867) (lf 972886384317235268) (lf 6509830175)) (node (lf 1581247) (lf 954857684640268332) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 9002749779680795328532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 1062940778772611104) (lf 13355786375)) (node (lf 59926403915789) (lf 9297933715856727310360) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 9298239976024551850036) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 8707529810309797806088) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 1134990677303123992) (lf 1098968476816900132) (lf 1204243)) (node (lf 101716973740197) (lf 8855211861385427648542) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 1080980466318344270) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 8559928838321111941132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945329673) (lf 810743601377476654) (lf 1107993268392067120) (lf 48929945329673)) (node (lf 833265998702641304) (lf 864791195288076342) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369941) (lf 738675560972320788) (lf 8389369941) (lf 8389369941)) (node (lf 794689) (lf 8781388847497343172622) (lf 794689) (lf 794689))) (node (node (lf 10773348927599370608674) (lf 131948912115779) (lf 8781713136357328388164) (lf 10773348927599370608674)) (node (lf 106115624304824) (lf 9298239971626505338924) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 107762541953072) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 7969876226739257507860) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 108861717741590) (lf 1204357)) (node (lf 56628540203047) (lf 138551552344142) (lf 1108019662040252532) (lf 56628540203047)) (node (lf 954875284410613892) (lf 918829986596061230) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 11342651529) (lf 3408249) (lf 1071957873766367264) (lf 11342651529)) (node (lf 25841409253391) (lf 8264961083723387158552) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 8855446061760190873654) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1098953083653980168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 8707836070477622345764) (lf 117110136283283)) (node (lf 65424633258023) (lf 8265006123018195828766) (lf 65424633258023) (lf 65424633258023)) (node (lf 14161600663) (lf 828747552714588168) (lf 14161600663) (lf 14161600663)) (node (lf 7986913385) (lf 828739301008605196) (lf 7986913385) (lf 7986913385))) (node (node (lf 972861642219094152) (lf 98966985883700) (lf 1108013059601662000) (lf 972861642219094152)) (node (lf 1548349) (lf 1080980470076670036) (lf 1548349) (lf 1548349)) (node (lf 106389051217826615441096736) (lf 882790749182656534) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244303) (lf 8560226076996030562318) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 101716168335497) (lf 1135039060579942512) (lf 9076861052532334362712) (lf 101716168335497)) (node (lf 12101532535098593321028) (lf 819754093060210740) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15772246187) (lf 1107999867945271376) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 774708756306296856) (lf 972891874627551264) (lf 13758472331)) (node (lf 62126769446957) (lf 7822338305145354944536) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1080969471202017344) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 1098953083654111240) (lf 7584161873) (lf 7584161873))) (node (node (lf 10256524826167014998022) (lf 112161461657676) (lf 7674728331454972461094) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 1134993975838097438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 85221546786828) (lf 5973286937) (lf 5973286937)) (node (lf 860217) (lf 7969930265536739541004) (lf 860217) (lf 860217))) (node (node (lf 10551816850933027094542) (lf 1008913531129298998) (lf 8781587028970692018232) (lf 10551816850933027094542)) (node (lf 16980091053) (lf 7527091331768779194412) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 127553751547936) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 882786895388737556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 9003074039953478221846) (lf 13221798021)) (node (lf 15772000427) (lf 819747501359153176) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 6124958618387998687240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745353871) (lf 918841536568459288) (lf 747687701318516772) (lf 11745353871)) (node (lf 1482805) (lf 864783498035593246) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1135030259721961544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 8560226073697495678984) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13745439023113) (lf 918828892922937388) (lf 936849882931986480) (lf 13745439023113)) (node (lf 106115288719541) (lf 95668786495534) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 85221681004558) (lf 1810635) (lf 1810635)) (node (lf 2015470) (lf 747675606019473422) (lf 2015470) (lf 2015470))) (node (node (lf 4362346521) (lf 1080969474624847936) (lf 1098987173883838532) (lf 4362346521)) (node (lf 12819226783) (lf 7822338316140471222316) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 828743699055116308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 101158828245024) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 7822203197156533583896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 7822284278442500816950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 6051207670890045292552) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 8707691955289546227748) (lf 14161191059)) (node (lf 103916265447573) (lf 8264925058224903012382) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 1135039055815114830) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 8707529812508821061644) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092911641) (lf 864786790463569966) (lf 129755660517424) (lf 48932092911641)) (node (lf 499755) (lf 1008911880922333248) (lf 499755) (lf 499755)) (node (lf 1024093) (lf 81372115238932) (lf 1024093) (lf 1024093)) (node (lf 3293443) (lf 8707610878401625505806) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 138551552344136) (lf 1044949476047650896) (lf 99517413531813)) (node (lf 12953551032) (lf 7822230230848925761582) (lf 12953551032) (lf 12953551032)) (node (lf 1892455) (lf 127553751547952) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 936857584076980244) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1098960780235374614) (lf 1204359)) (node (lf 100617059377319) (lf 1080980466318344259) (lf 8781695128555888640080) (lf 100617059377319)) (node (lf 15503777927) (lf 1135002771931070510) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388457) (lf 114362498113616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3375485) (lf 972885277557686304) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 7527136356769936703512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 105558351347776) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211049) (lf 7674584199774221926408) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283269) (lf 1134993975838007326) (lf 9003074047650059616292) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 86866653675550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118761350283414) (lf 972862740790706184) (lf 118761350283414) (lf 118761350283414)) (node (lf 974937) (lf 1071933684510490636) (lf 974937) (lf 974937))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 891820490707468344) (lf 1302683)) (node (lf 8389140541) (lf 783720897994670124) (lf 8389140541) (lf 8389140541)) (node (lf 15101296856) (lf 1062934734277804054) (lf 15101296856) (lf 15101296856)) (node (lf 3162391) (lf 9076861011850404134926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 936857584211197974) (lf 2483200005)) (node (lf 128105521160357) (lf 6641539518842936737816) (lf 9076897090125446414440) (lf 128105521160357)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1062977065811017832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 878297595049787416) (lf 1107999865461932064) (lf 112711552835717)) (node (lf 1369155863667154990) (lf 954846689524039704) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295916691) (lf 9298113881832055013440) (lf 14295916691) (lf 14295916691)) (node (lf 111225344864161882050265136) (lf 891820487486242824) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893331) (lf 123156577386563) (lf 1044943976342028326) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 8855446048566051340318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 936833944040112140) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024123) (lf 8707836057283482812428) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777367054) (lf 918839888039215168) (lf 9076770962947600744504) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 864785691287486508) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 135250333057056) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1044916484389994516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 936838887815544864) (lf 1543577607)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 954862082686828596) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 9002650693891923230728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026924169) (lf 954870333587488792) (lf 9002758795676143108132) (lf 14026924169)) (node (lf 64324987412517) (lf 1134999475678314526) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 1135019264605536332) (lf 119311307530437) (lf 119311307530437)) (node (lf 1108019665060905138) (lf 8707836055084459556872) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 31338296188951) (lf 1008900885470511148) (lf 1098979471933243440) (lf 31338296188951)) (node (lf 106115288719513) (lf 1080959579355742254) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 936833944174329870) (lf 1663131) (lf 1663131)) (node (lf 16510730430) (lf 972855590743441422) (lf 16510730430) (lf 16510730430))) (node (node (lf 303139) (lf 1135012667535679552) (lf 8707800059272789360708) (lf 303139)) (node (lf 4362592305) (lf 1008900880974069804) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 936839992360697894) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 1098959680723877908) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3244397) (lf 118753161773088) (lf 1122313)) (node (lf 1062952877763674276) (lf 6715425574329711493144) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 918834384642572342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 7674521149379438624776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 878297595452440606) (lf 936857585150722084) (lf 1220629)) (node (lf 134702591025301) (lf 810734799177547806) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 9298240000213807661152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 108861046652940) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84628054252200188107210760) (lf 954858784151855150) (lf 972891874627551280) (lf 84628054252200188107210760)) (node (lf 11585104751533025017898) (lf 11274928200) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14832804045) (lf 882786899080019988) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 972855590743572494) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 1008918477656555596) (lf 1107999870830952528) (lf 125906229469349)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 882806692436803640) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 1107994369917370388) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 747680004737122326) (lf 1335435)) (node (lf 100617059360903) (lf 1080987066810892384) (lf 9003083079038570184784) (lf 100617059360903)) (node (lf 44535120437257) (lf 9298077843139431333934) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542568) (lf 130855172530286) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624500363) (lf 3473789) (lf 1107993268392067104) (lf 13624500363)) (node (lf 855780147877691534) (lf 8855301930079440338968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078771788) (lf 1135012667535720512) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584210993) (lf 8707610875103090622472) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230218758660702340) (lf 95668787241006) (lf 108862791614502) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 1134993975838048286) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1098963530357309448) (lf 1777753) (lf 1777753)) (node (lf 7986683961) (lf 8560117989505461846028) (lf 7986683961) (lf 7986683961))) (node (node (lf 6241394709) (lf 1080962874132160564) (lf 972886383511928888) (lf 6241394709)) (node (lf 499757) (lf 810742495758942252) (lf 499757) (lf 499757)) (node (lf 876645) (lf 10402267168) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 891795199523733524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1107994370051588118) (lf 10000343173)) (node (lf 1044936279962468516) (lf 711652309242986520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1099008061853302892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 864774695634100248) (lf 1108004263508508704) (lf 43433863667727)) (node (lf 3691405331) (lf 8265096191712208519192) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 954875276826345544) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 8707745983091911983112) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893319) (lf 783720904101576748) (lf 8560226090190170095654) (lf 10268893319)) (node (lf 3825655861) (lf 864785697729937452) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1071941932861472780) (lf 761931) (lf 761931)) (node (lf 8389566573) (lf 9076861010750892507148) (lf 8389566573) (lf 8389566573))) (node (node (lf 104464276209814) (lf 107215269249088) (lf 9076861034940148318264) (lf 104464276209814)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1107966880112705556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1107975676205760544) (lf 2617434119)) (node (lf 59926403964941) (lf 774702704026288152) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 8855392017465150701620) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 6789068426640514777096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114358739894408) (lf 1080953530968047640) (lf 936838887815643172) (lf 114358739894408)) (node (lf 64324987297813) (lf 774706002158518302) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 8855446073854818779212) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 9076861008551869251592) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619751945) (lf 1080971124496269356) (lf 1044942872669356080) (lf 18143619751945)) (node (lf 101716973658265) (lf 954862088324022324) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 8389533761) (lf 6125057700878335901710) (lf 8389533761) (lf 8389533761))) (node (node (lf 1400995) (lf 10939383880) (lf 8707836088069808390212) (lf 1400995)) (node (lf 4362543137) (lf 8855392013067104190508) (lf 4362543137) (lf 4362543137)) (node (lf 15638241445) (lf 1071947981182058534) (lf 15638241445) (lf 15638241445)) (node (lf 3522861) (lf 8707691946493453205524) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 134148203610144) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 810731501045317656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588720623630) (lf 1135007169977581622) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 110620845065368920025317422) (lf 738665108095631368) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704458261) (lf 864777994370547742) (lf 1098987171736354852) (lf 5704458261)) (node (lf 9002857885867424759956) (lf 9297969747952281223198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 698136016694919176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986896951) (lf 738667307924226060) (lf 7986896951) (lf 7986896951))) (node (node (lf 119307280507029) (lf 1080971124630487086) (lf 1098992666072973360) (lf 119307280507029)) (node (lf 1548443) (lf 138549740404808) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 1044920335634071572) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 891813890819031054) (lf 3227913) (lf 3227913))) (node (node (lf 125905692565637) (lf 1080976073842098252) (lf 1098997069622706264) (lf 125905692565637)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1062950677531951160) (lf 15638257863) (lf 15638257863)) (node (lf 3522869) (lf 8707836061681529323540) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7641448001260e08429dbc3c707d54ed61d58302a6e707649b953b38bb2189c35c8670a76316e43455391875a0bea885c5dd0bb643cc9c8910aa75f0f1c92253ad83ba4a0227fc17b012113ee27d854d09fd4eae1fb8412a75316a434553a784260adc97dd2fb0f954e961be829e8f2f224c3cb539987ee4e629d1c6250c914e860748130a73f16d42db8026a73b0fe42ec939980924e629cdc46b08ba1562286c50d0ab14e662368410a72f1ae49c6539182ba015c9c8422583ba08929cac5ff2727177430f539180624d8c03dd30100f5020e00e80b88103189c338400181020004041538f864608929c6c6270d154e2e35c85fb0d154e2612b8670a70f028c072478787ee1e1a9c2c6b90d154e0e9b2866ca6ff441495690f69f870fc4018840526c613149bf910b05ee3f0a9c0c7a50f614c069808820a6ff00c42029363097a442c2ed9322a6fb07642fc831304291e1e0268412812b1e1c04a5377805200c40169376a6f70f4c3a95379810201f40a7802900624dde7e190f309d24dd61fb85dd08254c260ec815b06164c2404053738512084a9b8c04525c14dbe005801b0bce139c209536d89d60bdc08f536b8e2a44329b4c5050ab14d9e1458212a6cb16e4378536387e2174c2618404a5ef0fe497b536180e64a729afc53326bb12cc28c535b8da2179c2e15359898a10129abc5e709ce4be2929c3f724a5415e0aa9056a68f0c4c9a35355805e00ac782535390b61e0a9a8c183066b018c048433386660e0419a412f80b606b4097534f8bb6187a972c1d725c94d1e0ec9346a69b0764144821301824d2e3e7878f91161e3a9a4c00f001605229a3c5f500be08529a2c1d901d20544185821502621f449a1c87f0f310c16036841886030c141bd8300a68315c42ca528180e64a0299fc13d0a314cf62ee8618a6770f343a953399cfe3eb40b390889cff05940b88fb48df7396c74782df1cfd1bd607681188cef1bec2d586f48ce719dc2d48672a66f227c3edc8850fb54cd636f86e1196d1f7e40e87dea667092414b53318bd60822997c32b064a08fa996c4df0ab14cae36886f2a6531b442f386f283830dfc1bc81c0844f0f2c1e78226a64f17040134873902a21ca0f4c1d70066099c0f4532581da047a991c6d10ded4c868bd917d0d1e45e298fc3c507d54bd61bb92f5112d4c760ee931b8c16089a98cc37d07060faa409c377103a204a402c89110094c5e25a86d6a62b077c1268026a62749141b08118a6230f0c1f251c387ee1044006843ca36f470c3948727236d470e8e18733246146ce389871123654c3e1bf838b04e94c360ee86070b854c2e0ec8155062601e4984c215260f493c3bd530586fe1562981c07d0f831f04980c8950ef91fc644587f0a5ff184c10992fda49e21aa97dc8930fd92136448884ca5f30fdc97bc04308254bd6452880883db075c93f81ec88070fc420152f381fe3eba978c1d703d14bbe07e8aaa9f3b057c0aa816b1f394bb66d78d7f02be053468c80631b294bae9758d03029a3402975c15f02aa358a974c5fb0c314b9e1f885cb083a100a972c2d90b9a00dc0f552e38dda1d1a970c0ed02354b7e1e981bea5bb0f4c3aa413b879604ea96dc7090ea54b661de812703654b5e1df80bf03694b5637486e50b8506fe0cb81be88a70f1c3a98603075215d43a4862702451136226853f08a54b4e1e38754a5a32b14967c759158d4b362bd874882471d1c3a486d10bc2170a08ec11d001e048a1f7c1db008217a417a8235040d0fb61f7837907d91db6026840e8ed700243b6876aa59718ac21e479f91221e7a964c3d10ead4b1e2ee840ca58b177c116861ca58717340f444ed879a1d4226ec4dd09da1562960c2cb07194afe161832ea57b013408f52bb87ee076c0278026a57312cc2ac52b7849609d23c9c8950f2521ee449887aa56b357c2ac52b38bd6013c208482590b62092958c8950f814abe1678364a55b17fc95547c980960be408f47738ee61f22050c19b01414aae1fc8418a5531814953c60d05414a761fc929ca52716042c18bd68f5f4a4c3d752a588fe4a8e3ba87b4a543089c303929f8c161d5a94ec60d08314a6e3058224a5330774113529781e2052294ac0ed029120ee41d9293914a2172948c10d0226009a947c24b05494a362bb84f6a517077430682268f17222c3c5528987520faa943c8a510751e5643f879490ef222c43b47ff8da21bc23bcc7790ffd4a161d68748a507225441052818c1a089241fc7a510bd1dd63ba883e8fb3226c3ec527f904a216c3e3527d8ff222443d3527b9042225443652798ff2224444e527784960a8293ac5fd0c31188e2ed86f30b661862310c6210b4e188a939c7771141220e3ba8882a4e30e9c1f2526f86ba490a936c1df03c20e32935c24b04f50ba60c782e9032549a640c87a591361e92933c1ef075609d23fbc89b0fed49961fd83fd0ab1498e15e82e4a4c30ce418c525f80e2106292ec2c324b7092c1d5838ca4b315bc0d25257876e0ed45fc413b832e04ec0df52558bb61862929c5e7082549463df924f91261f2a3f5c7790fd51f9e44287e68fc322943f0524d832e0702925c4b309f1226644d8898a49322943d747b790ca1eda923c0a304f549161ad9243874a0f92920c3ab04ed1dde3bb87aa9e673cc478a86951e6548fe0cb813d037d) (ReplayFast.packedGroup 6 0x109c9068067162e500e23d93e4a80304947cb81e3245e464c06c8f3f04f243241308159035a06748049401011e061c8df83db15964ddc59f5401837a28ca7e1c05b0f1a1e5c7e180c0a7ff08bc04853fd847602429fdc4c508094fe69569234a7ef452413f93e0a7eb017414485f5274d4fce34d93e4a7e3119490e47c58f8a48d29f7c6010bbe49761128223040e497410253ed8bd6081a9f5c38304f54fa62f58204a7cf1cbc91a53e5a50248ea9f1d3c924191f16956920c8f2b1e543e253e18e6646fa886c03b080a07ac25e910ca5fb17d497e53df90060c6223cc0591b8511ce239854f08f14f7614e86072531440e14e9102a4f749ec95044db89ca136a096c0e902a204b29edc7db0f214f6616182faa7af0a3433f53d58b6219b2062c05b018918762fd861c818b06b406253d3879a0e329e8c5750e854f3e2b884f6a5fb1fcc35992fca79b0f4c926410f821e03d2950c03525414f162e98404a74708cc048539980864e3e2ee8410a6ff17f430f53798bf6187a9bbc3c503754db6262934aa6d7154c2384b17837a2c5a9adc8471045152e3dc854aa6b313cc929534d9b82156230ec5d90d72187293dd27b25fd4bf697e92fea6974bfc2e5803910da4a0c20247f380ba1fca985c5f504254bfe2e58612a587176430c52a188864b9a8d9c5e30821030e061934b0425440e3038222a1bf2a740e28a429cff074c54f48a5817a1daa44dc0572615224e02e934c912317d488144198b8e1062445c19721bd22260ee92a0910f0fdc9ac488583124db2434c0550fe5219e34a93a290cb01649b9485b87ee4d6a42cc70f2365215e0eb92c2909f05ac73f445388a64b4a3a0c7370e81079e0eb81e683cb075c0f241eb83ae07aa203c3f1080d08460ec821084270764109481d88424bfa403c81d100d1ee640e87b88f5b20743d6484190ca213a41bc8651081205643288368f4321943d04771902a1dc23c2c8150f091dbe42d876e906b221441a40eb912203aa416c89110591fe644887f890ab226c42a476991361da204ac89b012920c644d8830901b22944064801914a2002423c88b108d1ef644587bc8013224c00446cf91121b3a42ac8870d9d169643485a490a7219c2d2454b90b2152a408c8550a95203e42b854a901b214c2a5437790220dda405c80d06ed1e4640783768ed3202c1bb40eb8f2203aa004c76900111dbe3b780088ee31dc4004430587f20c12113c1dd044d4cc60ed933083d317440f452cb87f64b2a96bc58325ad1db61fb876ca6cf0f0c93852c787ee4b1a962c601258903d60cc80f484ab077c12a422383ba088a21ec3fb087908260ed8208840f076c103420383b6080a102c1db0409103e1fb840e882b0fdc20a42cd83c20b32100c1db040106f60cb81bc8377065c0dd441187ee1042206c3f708190cae037832aa5b70f3496d528b80e64a2a959c3f725654d662328410a6ab0e1c1c1832ea6a30d9c1d28368a65b12cc28a531b826a009a13fc22f10e509e613c837d04fd415e2109056a5ff00e482b529b80ce4a0630292aaa4d3189c336525f8bc64e6292ec3c924b91eae3d5837710ca2042886c2cf023d441e032822f0f051f5640a87d4a20b10e423a510383b20a2c34d92fea1ef1ac430950f380864d42195c1dd06564a6a86fc1dd044e06ea3c1c1dd0f05212e44d884aa1a70b3c084505787e2172c9ac501da4d20f8a277c4ef26593d8e0ec8293042510161f884049e0b1a5c309421583b2085274bc603271921fe03781dd06564c6a002c87f0e5a0012439c1dd10e5370e016816700fd22560ec936690ff43dc88180050a0e4daa439c32125011fce2fa93728f97172c2f8869b0c251e661d283ea8f07182c9c746458f0a21cc309445b90e61e1220cc6a70c25001688290f70bfe0fe400284191d2d104e0c39378800b441487b85ff07f21e64002889500b2441487b83f90c8a370c189910d278a440c211815d21e617749dd868d21be4dfc005806d082610447b185770512143422e845b1e0a4d54883807904ca1e0c15a885b0fe5001600290de89b7136c2ac4005a20a43dc2ff83f921a6443482b9103000a1e6692f901c800b22540ec80590bf208543e8887f0f321f2c449877b0009415e44a81d900b2434c88685f9042a43dc284901d20ae44149bb87cb11261dec44a805900f1434e87b889500b20764289901d278a440c9bf806d1ec60a2410887cb0fa2224c43f877b0f32225402c800582ba001244ad10521ee17fc1fc889521a54d1602f9344a79715dc27c53c98bfe4f1e1fc841980ce10629e2c50721ed0016098800500f14f0e2ff93c187f22256039841890eb225443a478d91261e3243ec88b10f94e8e13285cf088e4e8a9dfc73f0c994ef697d82b4a74f07649d35379807e0242885c5dd0f0d44263e588930ef601e2876c5710b313f0e003812c9043012406f478789d21e1a404c8a510120dda3c0c79910fe1e02322d10526fe43dc876806d1ec6019c74b8071203a01cc86980530016006c86f93792206057414493b922160004189877d0f06443444a885b10ea20843e987f326e616842ce85f71f8644248798411277610fc34686b9056e441c3ae8644a6f3437c9bc878310b61f4c9b985f90a0e4432876c07100ce01cc74b805300da3d8c86990ed203a056c18593b921bd4eee2ff933ca773)) (q (ReplayFast.packedGroup 6 0x17c497f861323d617142e48733009e48f48df82f50452081a439c22910e5487603f90512386031476f84f380024f5c906407fa386031476f84f31e7e00ac02b807f26a621c43bd924f243a44640628edf00ae470c91d8789246a17c4a1f922f2876184c97f85c50b921ccc8f5923d237e013c17a82070452464c44a9148a8771e2491a943b247550fe9a98871243a44643c4923524764f8ca1dc69b23254f8e8e1923b0f1248d42f8861325fe17142e491eb247a139c13fc04f275501fe13f807e8c8b191403e521d8f1248d42e680c51dbe015c8e184f31e7e00ac91d85f1287601f28e1c789246a4f8c828921d223217348e1521d818a3b7c3c4923508564874906842d245e10948f58e41256650f622a846110dd4f8e3c49235018a3b7c906842d27c5470e2798f3f018a3b7c01580572386509e13f8078a387031476f8789246a10948f5842d245e4834215921d09e63cfc0158e410efa1dec958924f03d6509ca1e886f08aa4aac2d385b1238550f623084e1081a1db42f3900905be48f2a13c789246a48ec039806d2292509c7cb486f8a021562279c789246a031476f84f3085610b4212921d241a48bc8f5804908ca50bc959840f0b8a179c88c84bd09d2142491e802f2012414416f814f01d2042608481ea89e7031476f886f0f1248d427991190b9a48ec2f891930d36184ca1cc87126a60002437c789246a13cc88c85cd247617c4a1c886f28774d4c4388f04a87348340628edf00ae41449ebd0c902da4f8a437c86f018a01f476f44f390de031476f84f31f2e015403e84f31f2e48ec3c492350be21dec9a9887b10e2464c34d92ff0c2647ac2cf85c527ae50bc23d921c89e7483403684f3018a3b7c8c9943b00b250e2a1dd23b018a3b7c80490c902be00043bd924f112a50e694e914889e7011c0ed886f241a0fe491d8789246a17c40628edf28723e5c04b806d004e03b4828805700fa4d4c43880d5243a1a6497f861323d61724279923ca873011c4379193018a3b7c02a923b0f1248d42f8869b051a01f43bf93530fe221c415a92ff0c26095c8f585c926620be491e542785264c2a437d23b0f1248d490680c51dbe00c48f5802f223217aca17921d0d3200b480480290be213cc91e85c910de184c23d88711f2e4d4c04b806d0002432495d8155284d21be3c492350052031476f802f223200c48f5802d201213cc91e85c9247617c434c861310de211c24e843f256513ce2f584f305f2105405a8208a86f1c9c917543589d21db2a19c5dd285d1e263c4920ca86301349ac542f8092221aa15c44f106a203aa13c0ed20a14fbe11693ee912b17dc44a47898f2a464c91d80c51dbe3e5ca1587888f8b211c3bf4789a84e46fca1880c51dbe464c02a877b0f1201f403c942f1e7e024c3e290092803500490647c5a85e3cfc0628edf286647ac21187c5241950cea1885dd009a50b42089119087e0984055542f818a3b7c906940120120114a1991eb221648bc21485dd285d50ce90680c51dbe108c3e2d22f0a121f12a18c0c51dbe00a4017802d22324024a16c2370bbe50a61798206a84f031476f9193247650a479f9427005200bc018802d223247ac80485df221648bc0b8942d0ef60004214942f910e4872a16c0c51dbe50ae927942b22924f0c906542b8bee2192a0fc2db283d50a60628edf0056509e0628edf2326015491d9427241a4144956815b00e601e48a4877b0bee493c4325427a41a509603892aca84710fca10c5d70805504e2fb802b2825507e2ea81eaa83b10dc318541b904e1e1403e5419805601e23cac5ff060904263ca8108a82f15d43a454158bfe4d3aa09c293282301f49838212a81f108c91754038bfe187aa00c0c51dbe053c0b3905127c7142491747c584fe41423c7c60d044509fe0aa90c8818b1f14906806701b2034c90e8f97280609fc3e2920d00ce00f49f191bf0316024411d9235232608bc8a480d31f2e1fcc3e7878f051243240629400a81b019404847c5a81e4f8c8df822f2292464ca06905100be08ec91a85f5046a446479f803304c2215c3df924f26e63e5c030821305161f12a07d40f27c646fc8648f3f08260674804540f80ce4832a06c27f2817142490653e788862dd29f1d3e327cd502635e8618a80f00cc13092f0807300e416c81eaa80b017c1858214a803142482853e5909a204258bc5e9040d09fe58b920d00ce09fc88c804127ca081c9f9c5a725554f968c9920d00ce4f8c91a93f3162e09fc88c804127ca2df4955860d0c0a452491d86c5051603645a793f90b4e08129fcc3ab24d54f96906806727ca4fe29fbc11524954f969068067162e09fc88c804101220fe49178421084e47ac90e85eb275603641038205022a0eac13d84b3070e4c549f0c13701e92c5e13f9119047248d4917823527c12116031818101211286958886d0c2509fe917827f01ae034c0f1827923263cfc130920d00c24a049569193243a48ec35092350d8a109c5e5427fa3263e5c58b905100c6128490e80d91e7e43240198261241a4ab491a93f310ae1efc3e1924f0fe21fcc15c914907b609fa250cb1720a23e5c91784a10b164322250c063094211ec3e2d3e52419128603187c5245e464c21386b309424834422924f0fe64fda13fc27f237d2c5e58b93e324692c5e7cb9401243a48bc86481ad024a) (q (ReplayFast.packedGroup 6 0x4fc629b93c58ae2165a5ecc39f05ca03f45598b83970620b61b083ec886312042438bd9086a312c633856d073e02a4321844f106620e441a882d0f5a227c0d481a70e821c8439186dd18be15c42cb8537150a057c2184bd9886a1204243839917b233442b680a9172a0fb41b08ac901fa06a43d488350896100467a8bd38ae22f4a5ecc6430ad60e6436f8741113e20d4054844e97a714c42cb4481a37e129c2438bd317662f645f38ba7086a15ac15e839d16924b4c1e3867907da0ce41b08a650dbe03f417287f50ffa4a1c3bb81a503862b9c92680bb0901490e3f58842a37f0f0490691bf07d60fb41c783a707520d5c1aa8b49094e295492684871706490c5c48b9516c615b407e80a9086a190c0d293b9889e4d8e41a87a8a6b3010404853018c124f1a921ca5503862b5291ec43d0ab148d644f8835089d47ae3d2879ca37f129c06a91eb237d46ce02691b2a45f10d4677520d87820d3c92151eb87820fac1f683a5074e0ea41ab83550ce629545be8b6316922e5436f80fd0a5e02a43218f371e7a3bbc2758676a3d3190c5ca51bf894e0fb41aa8b828403012c1005193842e0a7a8a4c3550c4144662ef8202a21b2f640548cd4a20702fc5ab50c98bae501a82bc041040941462ed85dd23d1402602a80789f2f059401c8f3f8f82000276fc68b0b521862721d303280d370e03593dc8f9313ac3e448a5805e4c0ca1d47bda7ba0a740a380d08f2351343e947898bea01649858215057a0eec03fc2970fce1e42003c07f000e137c90645c98bea1734359861289bf01b49404311805a370c98090568267011c07240ed89924f12062c06b2205001e0768007018a3b7c7cb805509be47ac018807d0ef6493c8048789229204cc88c804b285a48d443491928267031476f84df23d600c40038f9700aa01f43be928301da40240998189245e4d8c9ac817d20a2052c19c92b101ee1e248a48e4325e207ac1cc919304b24ee4186831102ff20243fa82e48267001c0628edf1f2e015426f91eb006201f43bd924f0f12452445280ed000e031476f8f9700aa137c8f5803100fa1df4958928320121e248a4859d0bea483491a94492232464ca038f3f008a443400b92ac81db46fc00380c51dbe3e5c02a8789229243240b580ed20a20c2c09940eda41a03b40628edf237e43240b5817f280a17240d580071f2e015426f91eb006201f43bf87bd0a1248bc2c6834303a9172600380c51dbe3e5c02a8789026645220bfc0c51dbe46fc864816b000e3e5c02a878922920c1c099d3b9232503b68df8007018a3b7c7cb805509be47ac018807d0ef61e5c3c4914901da414418590c9029606b409940ed800e031476f8f9700aa137c8f5803100fa1df4941900901da05fc9179363247a4d642e4940f27e1502e2dc86f6a7e340249f88120a80b4024076814900e248322e4d359000e031476f8f9700aa137c8f5803100fa1df49589009059e17229f8c0c51dbe137c8f58031000e3e5c02a807d0efa4a0c20192b12012012c02291191e7e02a49785359800e031476f8f9700aa137c8f5803100fa1dec92787892292167445245c983d60be488c4007818a3b7c26f91eb241a108c917850920a21e248a48f9700aa17243bd878d0f2e43240aa81ad025e001c06082892325172626f91eb018a3b7c9068423245e142482880311f2e0154a1344dfa0121e248a480c51dbe3e5c02a8e4309be3cfc2e4922f221613a491a9359223200bc148807d08564fc43b642918b9a00bc2fa80550efa1dec958924f10ae07ac434930b042a0af41cc828f052220243eb826ca6b3402402685c9245e13a42f593aa8b93402402693590e4648f226fd009009a137c91a9359247a50dc26f9235201201349ac923d0b921e248a485f5018a3b7c7cb84e9275617ac88c94050f9a21948c95405818a3b7c01592b1283e07ac8df82cf2763062408e523b8b664ec226fd20d0bba4024885804d2756137c95680710a3140263c49149018a3b7c7cb8055201200b491d91bf02ca01e40969051280a17d4906942524694fee016842327f550167cb80c51dbe01543c49149201200b491d91bf02ca01e43bd924f114b4dcc8c9412d8ef61e5c927877d03b2501418580e90b460844452812ca8030b640f2523ba01248ec91a9401232509fe2f5827ea8031e248a480c51dbe00b47cb80550fe61f4c9a98079029e059c828940b245d48eea00923aa6f31af499e523b818a3b7c0168f9700aa01e43c49149018a3b7c9bc9119005a3e5c02a877f0fe2464c144944b247a176c03f85fb0c321a3491d5379846e177c9bc807ea89b4d4c03e544b8baa0b7c03c87c103d55126025942ca21b175c886540f818a3b7c01884bd09d6503c2025447808a04827e1c1ad1f8551162f5804f24b9510e03783210449510655d848b158950fe024840ea8771734a0344158bd6013c20a478980fe181c3c453c181324b2a91dc2b707c2432290ec7f10569470e2e6864484ab18b412a4789a7824832279c5b90b521bda03fc78900fe41448e180c51dbe21c49a984f29e0b17342f8869b0942501a3c4d23b23861e2491a921d223217342f88f04a7c700ac9ebc05500f9487691d8789246a1a5c9eb922f243a4d4c43893e2a7af48743bd924f2476031476f93d72292016444a9192a7af50ec90e935310e2470c91d8789246a) (ReplayFast.packedGroup 6 0x9c4aa895111e624744a6808f091254944595527832e254c477894f1236252c0478489115e54960e18daaaa470e2c0cc83850336065c14f89412a4a009c4a988ef2a46253aa92c19712aa25444799523817e354c2238d22aa430dfc1c5827b033606641fb80270b5e4aeca8f95190aae0e142a8841108ea549c48d95231a5a548412080d72a0e54946915527833606641fb8027032e23bc95d84a71b36071c4ab552585122502a91c19b03320fdc013891b0b5e104421f85bd0b6e4aec1c285d103d21f0c43b95210482035ca83868b0d1a1294326875b12ad54862db85af2811547e0cc819b2a3a009c2db92ab1c3954761fc8e1caa3306640cd81dd004e0fe470e85510aae0fdc23b95188943128442b551b8d7a1aac4af551987f20fdc69a826512a2111c70149418332066c4a0893f004d545e1318d2aa697009c1fc8d349a63066c0cc92bb1a6601040258cfd1a4a10949a58613099221c46a093530bd200040b28d3104525452971c579075a4b8aa22c60d00e65112a8ac2f50405544e05481a6aa23085c1ac8242aa1f194432e85c2aa1b122c2af80a9034e4d8ca7f550b8bc6178427a55098c561562a83c1df03ba0a7aa82c5632895540e0a18145004d2ede28d851d096614e217cc2f9176d54061fb83fb08dd53fe2af94b4a9fb196c32785c2a8ab1b9c37585c287970f2c0a381bea8a716cc2d386f6a46b04f40de40818d760202463c41f1d652036463880d28a92b7e2b59235296520364638adf101a514aa3fc393055253f2a2bc37d06f251fa5dbc5e904110a9e2458c9685470a9c1c182a2901b231c56f94570a6a07145db946d0ab615cc64a8575193e15c464c880d0b3553f6124826c901b190c39b80a9073e121c64b8583086a113c4178839106a20343d6889f03521304a5953b9886a4ee2a7dc66108dd53e62538598a9ef1a14a7754db8e12536aa7ac6fd0ea553ce3b28cc2a6ab085c9aa82a0a9e312aca7654ef87a21d52a76c5750b3153aea558cd0a9c31d74668547181aa0a9274bc5350b29231e56f88c71d2e51c4a7094e98956539e29a859aa9cb1b7c3708ccaa9c320b45be5471905a52f4a709470a9c70d5c1f654e18eb62deaa6fc6e305c9536625d80f4a9ab0ea43a44e97918e2b7ca6a94d90eb220b45bf868d221a15d43a483c725a63a5c3a954dd8556092431f80a904d9536641694d8a9b7050419854d987521d645bf54d5a9aa0ea4a6754d78ff20b8aa6ad4d106c2071c5bd54d386c24c42a68c3c707d1533e3ac8763199d531605f9243852e490c24154bf878649baa05c39f237e1b8c3d688a329654a562f0940b0ce1296e190806f2529231e56f94c514b6070c46388c908a61d645554aa3874a443252dcadf28ae5314a6784ab0386296c46388c9073e114ca6493b70b322aac55183a50ab615c432194bf28ca2a943a09273237d533e0e18aa896372c6c14b54cd8bca080aa62c1c3038e2a9aa5fc1c314f55186402880a90071da4401831496371edc3f44b1586720fb256fd461160e2b7c51d83ed06c22b4256fd4c5163a515c56f94bf163e0e843ad8b1b29922c542b584ab0b3215c458c86dd015203fca65d4b324e606a2a64c4a5298f15cc2cc54c5a97e1d6458f54c38fc20a5aa60c8090fe952fea308b07297b0ea49db54bb84920aac13654b38c8615ac3a05461a9665182a5cc359047952de1b9825905c552d621a844ea96752d42ba94b2a96b16642558852a95712ac2cc54618ece2c6aa2bd4ab28ae5184429c76516391dbe3b78852a8c3515ca55946129671d7458f5461a956515c1d7946103a62c6aa58c7030e0e52be32f86530b8552b6253923ca957515ca278b06a9530e9c1f554a786aa0f92a46c35d07d9515ea2b944f038a2a54a2985352919521e2ba83af079a1d243a987550cae521aa52c3af28c1528e25385730b29526e058949aa943092c1e882a4a91b5234a29549f8aea165aa4ec6010c31526e0568026a93307bc11e54978bc64eaaa4ac60f0e69524e172877910a152462a98474a91f10d4224548d8b2e15d4a45cc9f0eb2166c2558c9ca8ff0864a3f54898d0a0f44150806b0549521e3018122a90b3274a41c759193d50b60f1942ca903087ca3fc0cd053d51f63d68850a8f712ac2cd54798b0602fc0db547783de0bf2a3ac3a7221951ce2598516962f09ec13b874501622c5aa38c1c7199d51be2cd8431895610c2a36c5350b2d51ae21a8482a8d3045417f546780d6009aa32c6dd0dbe311aa31c06101a151862ba945f8cc61d22a2bc14b28ae4edca2a5359846a4d62a2ec665016a09eaa2dc2f70ced51669518482a8af0e9ca2ad455039e071451d5455952a070c5835453838e071464d545187524432a07c3cf281d10c6218944f874e4edaa25c0fd034949e693c82e4a86f0c0c1c38276a85b028c13c44318862509e1d293b68863129c218857507521d1c3a485e10ce216ec2de8452a80b2134265444d81521132886c3c307d5339e26c855899ab0af4404448185ae09ba218c481094e121c2188cc319aa443462d8cef0c8611345e98ce6889b10048df9363089946fe1cc856501522f6608381a888630f1c24091bf094e10c46418c5319c60af41cf856f067e1cdc36f8bd90ffa1fe43bb889d0e8250140d4825f10160ef41dd8b27183a503e067924ca80b03f40838ab319b6)))) (q (q (ReplayFast.packedGroup 6 0x372468d8d810832171c7198e3f1b2e142470e4e3f80ae053c03c45c782ce0004804842d1aba38743ca8e36883334f43be877b0efe4ac492787f125e250eca00859d0baa38dc6ff8e3f1c3a50549dd82310d1a377415a805926e60a044aa8d5c8157024c05540bd86fe0e2c13d894f017a171c20c953fa502344a20cc879008600fc20c8d75033a369a20cc5510aae010c23b8265083154f611d8620aa6b1e1400045c7817a171c43cd2811a69171e05e894f06fe0e2c13d887900524a041328e1b0d4e171c3be87cd0fde0ad41409535009a35e44aa8d550fe640246ea814f02ca181c94c8d912a770c846fc55358aae154423b8e03088e54ce2128bc48b8f171c2ab81990aa215540cd9283256207a49a692bb1c06111c2128402a77f01dc0724baf80b217d4a8d4879817a253c43c9533175e1744a0387c310ee099403b80df09be385c71086ad088a4efaa99c879017a253c95686bd175e17ec2a8837f0e961744a0387c7104a0994014838b04f638842ab8551267a11dc7018447080e549636e8bd4975f1744a0387c30fe221dc5d785db0bf6099430c868d0c9a1d7415c54099c2e10a470c4baf80522ebc0268445087e1744a0387c726a64b1c27393791af638940b390091aae137c70b53798bf64de25d7c5db0bf6502243cc0bd0bf609944a7837f071609ec2ab81990aa2066ca9988792a6a4aec02585df03ea08dc23b953b175e5026a049524975f0dfc2a88749174215442aa8bd5175e041c07e8bcf14ba13dc29b875b17a12ebe5d08385071235c4379833f0da20cbc5d7553b8aa2155c23b837f0aaa1d2c27e953b17422f545e786e3020e3612a9dc4472a4a37dc7098d750d7a0b745d3863b175154d6132837f071609ec2a8953b0e963734a9a85fb00ee155c2a8953d0d7a54fc99e8476aa7f2f5499e86df0dba01445d08117179d54f62ab855108ea1cfc5ea553b80ee176ca9d80df09be3702a9dc5fb281154dea0d8402aa6b17ec22384451b7e4de4002487984ca02f41bf838b04f6155c2a888790d562d2435e8475000a11145a1487984ca02f41bf838b04f6155c0cc855103364aec2ef84772a6a21e4a8a874b2a6d54e62648bceaa6f2d0c5a595250c761af45a4487984ca21e46fb553584ca0dfc1c2833907ce0f7459f5533817a54bca98c19b032e0a74068552f80ee036aa1cc5df2805219e95887ee817b0e2c1c280bd05420a94140894f0052219ca8b94390ba24bc43e187f1056a1a9c34a8e390f2a387a433c38b070a02f415082a50502219aa96c3212691219e0cd8199257654b4433952b1c3d54b6a958d3490cf1a5413282b50fde21d44338e032a57183418254398aae15442aa94392a5536f60cc8197029605940a78dbd1b120c840a4552b860a4d32a1cc60d1b814fee22d807c817b02f494fc19b032e34c606880da9733016444a422980ae053c9d040bd86fe0e2c13d894f045202f4a8b8b991a56174402186950c4a00a497887c310ee1fc4324952501ae33f46914b998aa2155c4a7804308ee0dfc1c5827b045202f434a86252a2e2e642e881e90f8621dc3f888670c92549467e80d71aa533f614682b49733010c6df8419888e022c5a140bdaa2e372c05e8d3f0aae154420c8d83009a11dc7088879888e2d0a20cc4191a7d02f62e88d3f005207a43e187c70f164d4c41280bd0086013468e8d830aae15442aa819b032e21e480480d1256921e60af8db2817b34fc01485570aa2065c23b8e11088e2e645708403080e02f468e803f011a360c07f8a5c817b155c2a88555084a02ac70f8e39017a1e5495a4229929e012c1148d3f1b0610660ce8db2845315442ab819b03324aec23b894f00960104014837f071609ec34a8229083234cc67e8d250b9e4fec69682230bde18046988d3a8833066c0cb82650832111c5cc887901a2548243cc385253e088a20cc2650832374c111860d1c0510661458b3c84531a5402580410336066495d802903ea54ac13288791a2235d41148dd3051617dc02c82b525f6084a114c19b03324aec114822d1bee382c0b285f12a5a50e420c552d870a0e242168e031c0e4a2c2848507066121e613284470b9e219c5cc8ba110f20a2c4128403080e041c6b58d01045a10946bf552b8d2a012c020819b03324aec0148d3319fa34942e793fb1a5a08b469d85f11a614fee0cd8197051617dc02c82130f9a1f4c941935327f634e40688d23201234d40a795298a12349a4a7c94f2a4f0e143aa5517aa4e545c69e552784c209946e45521aa420a341448ddeaa43155c2a885551a9a0a2c95a49558336065c068494f86fe0e2c13d8557033215440cd89551be234bca90894f08ee0fdc01385b72a474aac6f4494f9b76099c0cc819b129e111c6f383f7004e16bc20855218332066c0ed802707f237a2a8fcdd30512354aa8cc199033654624aad51f0332066c4aa826304ca34ac0ed934aaa37066c0cb80d105025042a8cc20503b616b4013495586fe0e2c13d95192a3e54842a8855708ee548c4a79525090e02ec33c8199070a066c0cb894d2a36076c01385ad12aa23cc48e82090b0610d492284831292210c1dc81c50f7206d2a8dc1990336549c013891d2a360902a93c91b04821af4355895c929f06640cd894f12a2009aa92d525088a110469955259a6e111c702494d8332066c0cb80d72a4e) (ReplayFast.packedGroup 6 0x549c6af8d611a25357e43c95270856358470b4b97972e10942158e04972f345420e8d1089cf00ac2ab85510aaa4d347018e1f1c320984a1d85e32a96118c026840d0d361f0c3e38d7909ce1fc49a98e21056a38fc387828105163644711887f1ba9296e1c583850336065c06892a7060922963be807890f30c443968e41114a21e45cb8a5b172e34c61c583850336065c955860d054234c26accd5f1b06366443480e9029e377c09883072531351e71a87cb1c0d303e02a80571ab214246a34a5b8056066c0cc92bb032e387c70187cb0b9621b4438928326a61014000807d097a052c02c805714b637546c88d7902920594a9d4b978e5a2294720831110f201ec5cb819b03324aec6a085cb0c4e00ac2f292810d62303c2f785f50d163754140829d1aaa4f8c3be877f25061fc420182b5087e4e226a0d2811c0521e669c8d4110f234fa6a0c31100f61a6c6a04d438bc6373a452c3110d622e5c1888e410e5a183c6a188a516fa4a741204e1389ce10326a1cd391a5617340178d35250234fc2f8861308b6350a6e2c5091b1d358626f80de972f0c44720872d00f62e5c9868d611b8a229630785570aa215549a688a51e0a016402a80571c3e37546aa8d91018a4f7419082449b8b155c0cc855103364aec2388e031c2e076c0cc819b2542110c41389dd16ea1e1401381f50002012c62180fd1af13586720807b06221cb45cb930d0aae06642a8855503360fe46b08e251c2637140ed92bb004e381c238804b2542110c27b8d7d104e32fc07f95349c272294782805900aa38d46ec95311ab135863078b9700f60c44720872d261a1b2434683f9005606640cd86270c0a4ec43be9353250621c46b081db0bca4aec9fd85c31c264a8497f80ed0be638b43688e2e9c271c543908e150da2384a6b0c7151ac14fee0cc819b03b64aec013804b1af64a846ba53b180564f8c03e805900ae14246c595311a8d4c363468d391a6a350469585cd005e350c9a988710c2617cc6b0c5071ac1350e03e80572a51350669a83f90332066c0ed85e52576009c6998029009634946a08e3f2a5135063be9353250621c407687cb25fe350469f85f30bea189c6a18d2d0da24c3287bd3fb25fd2e5e7208b9700f61aec18885570aa2155487b8d35269a3c1470f50f780f61aec69a8e1f0336066495d868d032e17c46078c11901a369a607c02b0b964bfc436887125064d4c2028001097a052c52d8d7902be36a25cbc60f00f61aec1888633032e20341c58385033612ac25492ab273e183415080d12a422d3c6098c0f182209040fa81f117d62e5c1cd950c9c83065c4068d049bdb013437a4dcf88c602026b0cd431b9e2294782805900aa39146f195311ac1296e0cc804b02351066313930c86230c4420c872d1bdd0c4620c8def2a4643dc52d80291bda34bc03d80bd0622342c212842b1bce37ac6f4804f009a118c6dd8d6d081a551c0f587c726a6390287bc5cb0b9a379c0278dba9bcb07ec13a4a5baa4600a400880131bda10646f7807b0336065c2e285e30bca17846f38dbb1bea55346858051084a43dc25e9291080a209c3c28773283e379403e805900ae296a87bcdef1a1610946dd90f70f8e07aca0f82cf2762379287bd35300fa015c87b554d9bea36ec6f3837f0aa20e242aa803f1ada13f418184c905be022c5af5523a73e548a993c199033616fc993554b8bc655262318410aa8f13a42738d6d05be37d2aa2c1c70945550e3bd807caa830e1435c8754aa73242c0e289c8a73f06640cd939eaa670e2c1c2819b032e17ec30082a101a1549635f8620aa2f16c433a4a5b9b1a296c6e855159bd650562ec8baf8d7e18624a7c6b90c3102f60cb880d1b3d01ee4a780bd1be234bc03d8de7175e013c0268d6d008600a46dd81e90f8e4d4c6858de91c83142471f8d8c975f010c6858ded1c8210b45d74f3f8f8201e2720c0431a1601346b68ded02ce013c6dd8f3f03d101ee05e8d2f1be2253c2ab85510aaa0ffc2e7844708ee01ec1338dbb0082012c6858d6d1c8237b427b8423098a32fa720c0411a1600a47208403104e1e140258d6d0082342c000814f21ef36342848de89c8310945d7c4191bdd01ee2a8855707fe11dc05e8d2f1be2111c4a7837f071609ec03d80410096342c6b68baf1bca059452e8e41174207d45a14e419ada0ffc2a88555020e2f3c29984f6975f2ebc2f49515046e54cc6f74baf9ada0ffc2a885551bea13f4a9c407b8aa2155c1ff8477017a34bc6f88447129e00a41bf838b04f636ec1888d0b00a22ebc03d811705ee2f3c3a595251be92ebe2238b43048a10669568de880f7111c2e78419029606240be8ded1b1a108c02b807b0805106622385cf023a12f420388270ee607a2188c03f1ada06746cf40bd817a387494080bd129e0c4468d80411b92545c20c8e0f1a7a38f4864886b0f861fc49568e37083a1a6c7148cfd01ae3572435c1970b8f20346d84311817a253c20c8e0f0052500471b8425062238742e38e3d0f960c14435860d249e2e646ee45c792aa0a745d78ddc862302f44a784191c1e00a469e85c71b92012ca008e37084a172c6c08d5d00aa4f8c18893531c6621c487b85f31c82141c70e45c78b8e38dca00d2ad1c39171e86487c726a610949f1807d1e0a357402c8e3d12aa0a746ee44198052013c021804d2a2e)) (q (ReplayFast.packedGroup 6 0x175c93f90c8927f035c6a4493190f2031403d88ed115a022c9cf92ab1a69247e03d8879018a23b4456808b123d24ae7018e1b0842386248fc1990336247c490c5ad0b5e009a48fc07b10f2031447688ad071606641bf819b123e009c2dd89210d7e08e49d849219242066c0cc891f004e0fe403d8879018a23b4456831106fe0e144958081126208bc11583e72a6a252c4a4493187160e1415080d72a42250405489749257066c0cc891f004e01ec43c80c511da22b4188838b06fe095c13a822b12560fe470d492b87f224ac06b8dd51aaa387c3f9869b25f633f2495d39f07160e1435d80d7053e4e32490c19b03324d2c48fc07b018a0e2c1bf838503b609d4040875491db178c0219548915b031443c831107160dfc45681db04ea246c476826101ae077469683852a0e348c144891e91db16dc0ed9546915b21e44768041007e24844568d2b033a359a456c87911da0dfc1c5804104ea2484495803f062222b41308d24915b2484476819d1a6622b4062887906220e2c1c2819701ae0224691880d084234d469c92810a1234fc1528d27051a0534525492b832e2b2c0e180891491248643c88ed115a0c444908d2904c250ec3e187f11b524a0452d8db31a921a6c67e49218082366a48ec197101923b60cd8199004e16b41fc8879070a065c476891d040e0244937892b038a36a248ec3f906220e2c1bf82752a6a2472456c8ad126234ec188838b06fe076c00882751b8e098448e48ad924224c469d8879018a035c6ad807b0d760e2c0cc83850336065c6d7819d1afe00fc9cf8027271a23b414f81ad038608946ca8141115924864988d3b10f20c44490894f07160e14152893e929f031406b8878927f24c43c78e1a924338e41c583851bb60a84145819903362484013803f1b5e06746bf4931818a549403d40c590f201ec49f8931018a253c71382330c39253e43c893f03ba03140cc819b168a01044a74b45818a34dc188893f126235f43038223050221e40ee953b1c0a01ec31385570aa211c41c5837f0aaa09d46d18005287624745a187c3007e1fc45a08dfb080219c45a285e109f935f643c893f03ba03140cc819b0116253e01383f91c2d031643c893f03ba54ec18881990336253c0628233045635f41fc93e69afb35f470d527fa4fe100a6bec5570aa2155470192a1104e1dcca1d934c978b107470140c5927e0314498494f927e24c44a780c5818a03824a7c879127e0774a9d8d33032e08cc69d841d1af924c62ab8879127e15440ee953b08e2253c498837f071608ac13a807b01164f72498c94f10f224fc0ee83110332066c95389311a6e38ac713869b178a0fe43c7802705020104002929da876487690e87c2978b385c498c879127e0774a9d819903362f14020802707f224c494e84431a694a761fc8e029263155c2a8847112612f161888879127e253c95381dd2a760e2c1bf8275253a155c2a884711a6a380c2218bc5083a386a9eec1990336009c2d685bb0d9219c2953c257254e0104a8c52a7a53a54d26d1cd3704c200124a7c93f0c0221e4119807b129b176430f494b87c20f746d1493f927e4a9c49f837f071654a413a88790622252c26f8da92a6a547a4a5c93f062221e49ee952906fe0e2c13a894f0aae1544238950d129a34a46d38daf083a252a4a6c94d09be54d2aa7c19711d6070c45555358aae15442aa8d3504c24d324a6c94d007e137c6bc819d1a69253e4a7893eaa3f54ec021891d011e4fea49fc38b2a524f7443c831100f60e1414f9535127e54845a9938b00660984aa6943b0f861f1c3c588252a9e4a84a8f554f8bc6010c208843f015635540219532aa9b356c1448ddaa71736e41448d4a96a7189c9c5493f862254d41c2838b053e0dfca94827516a616dc49f82612a8f4aac6e04b53a7ba0e141c5829f10f2155c0cc8551033654ec238950d16a6009aa9dc19903360fdc0218026aa6b0e141c5829f27ba21e41888d351a5a348c1448b532a674e7c9554b538aae1544021847101162d4c5a7848916a14f9e04580269297065c4a5880d01164f9c6d3494b8332066c0138197101a252c1308d9a929f01ec2ec9533129d4a9e1c58385254d54a69ee819b03324aec2ab855108e2076c43c80412a1a009aa91c8dd0386243aa86c3f910f20dfc1c281971a6a380c22189051b5206740e181c51af2233c4dd818707c94f7643c81990336385c1fc93dd293b076c0208026a7bb36ac69b887906220e2c0cc837f0336065c13a800504c24f7448e88f3811e4fec01388f3038622ca9fdc19711de070c457491d8332066c48d891d004d4f7601f819d1af54ec613a86709bf71a3415a82b704ae09841ee80051bf6010411a9518a7130d7c11e52e98bb21ae49744e25a712381c20f8e24a713108c2148e049afb20346944d719afa05c46b8487990f20392986c07d260e2252782cdd7083e374a716c05922122252698ce2b083e384243cc8791c5a34c243cc8791e0a386a953c2a112a94a7e01580311a653c16716807b0d7e17641c58385253e52741504e35977e071c56e4bef846e188216ec2dd17dd38b603d86bb1c5a17649744e2f9c06108c70c4e2d90f2373e9408e1a85f3012c17c4d99832e20346d74d5f8d764e3243cc07b071606641bf819b10f2549c6af8d61257609d46a14d61a502344c2128d409abf) (q (ReplayFast.packedGroup 6 0xa4018802f005a24fc92f8d3a92ab352c14089549a7736fc6ba85e51b2e09c410482f304851f06273807b032e34ec3e08029006200bc6f7846d182137be0cd80b904e2497c6df47c19c0e37bc03d819b1c2e11a406a80b91aaa095c13880551b8201f43e088569c0f37bc703877d00fa000402c805500ae35546ea8d911b8636a4190816b1bf1381e03d85570aa215540cd92832562383c70392e7087e02e412b827110ae4d32707d25f00f5381e0cb8c109bdf01ec31380b10166011c0228049032e37bc3be807d0002016402b814b1c0635e46e08dd51b22172c7cb952d1bf137be70192b1250601ec2e58405097a35e46e080ed03d6388416781030bc2000437b867126a61b4434688711c4617cc97f4db3887e11a42368deb25ce379a6d3c19b1b6534ee2738199032e34ec0ee8de91bde387c2f8869b1b4e1f2c2e5886d10e24a0c9a9840500fa000425e805300ae052c6c88149064237e40b293711af1369e03d81990336380c1fb8049004e369c02991c29bff095c05c4dfb88d211b47024def80f600a4018802f1b4f155c2a8855503364d346d38e029a97066c6a98da71a9536ce0148db29a7734ec6f44db3806200bc6f38dbb1b4f11b46d1c271017134ee6ea84e71a76065c4068db29a77016403d819b0d36225444880c50fa6172c12b935300fa00a405c846d1c05139e01a8da72a5e01ac6ea80352a5e01ac6d1807b1b4e139c69d8dff006a014c03e877b249e4c2c70f828b1bd134ee01a80531bde34ec6ed8e3900564c326d1cda700f637ec273c4e71b46386a6fdd52f1bf601ec313803500d201ac6d380531c3634d46ea8d91005601f43bd924f26164d1c14080ab1c4537fe0158d349bf701ec35d93be9be3048c1c287529b4710ac70b84251b46380a273d30f1bd2386c69a842b084a10b470b8e031a86139a6eecdef084a379a6e4c5f7112a084c6e3c2931a9d36c66ed8ddf0f96374a69bc6270c0a1aec3454d2780da037a2e3cd571b2634dc6eb8d270056024c14485c69a4f00049f18d269b4f00d4036952e9b47118c9594d97808e365a694c06b01b9349e69481551a4d346e0308d1a9b2f179413882049b0307144834d7d838a071c4e64d5d9202074c4874d3f8bfa4e4a68dc0d30069248601e8090910f002c01e80348f1b06640cd89208b470dfc2a886730ce217843a341098332066c2dd85bd004d02ae301868a80f701ec0558d5d00da3872060c5d505be0422055c07b0156365c0388e1c81571e3468d85a31c1e01ec00580c11c52021c0559433110e34f62f58240815701ec3c6808701551e3605d8d1b1bba0e2c1c281971be20a7c144878d1599346e03d80731c39171e004877a8b47065c2e385a31a3600c42118e1d1c6601ec0388d970036002c49f8ddd0a0e36c4003889b8bf2226a4f8c2372805254e144815b0616402498382108b4727c403dc5a300f524762f38e128b47500471b80c11c520e2c0cc837f0336065c06c8d1b1b6220342128e0f25760124232891c825b494497840c19c3a04b40608d3d0092168c03395328b47168c691493f8332066c0ee8073004d04b609684870aa2155c23785a3018234f4071838b06fe066c01e891d84ee02e2435c5d700764c0c97845a39be204b46e480c11a7a121c1c5819906fe066c13b886b01a6346c6d8802f1c3a01b44a9802703ba377448e85a309be365c49f8e3c92a7030469e80d31a3636c40cb80491c1e107c406486b8aa2066c0099501017104b643589531bba34fc0298d7d1a3610ac20f84290b46387471b8e0f1c66365c036910b1aba36040169439046e38fc0968dfe9afb27c469fc0c11a7a011c0ed81990336547401349539a7e346c032951d12a534fe43581990336107c70e8e0f00e64aea691c48701c51e360d68db0818321ac0608d1b01461e32060c0c11aba028c69149538332066ca4e40c18182346c4a9847b1c7a4a6c70e49538182346c4a989f180ce38724a9c0c11a36121c2ab8551014611d40cc819b12a6383c22189f11a7d254e051838b03320dfc0cd953b257627c413e80a912a534fe4f980271b6200fc0ce8d808f1b121c2ab855108ea10ac20f8e371c1e1774208800b00f5168e2148e1d0a1238ca061c2930bee11ec06140c180ee02ec051848701b900260ec878d249e084c10880c10b4604a40044d39885617d48e14d339a662c2c0e18a989a67073c0e28a3e9a5b065c2478d2b901a36a2691c06100f52556036895496ef002c0684b45a6b6100a568c1c71611292603580d092eb2e5c87b8e04929f2dbc0e28ad2929737ac71588951bad24fe0aa8e2c9263019c6aa491f884a10b470348f796ee2d3c05f8ad091e7355423d8e1e915b23040e188fc8f1f01cc3c7487990320f8a3c5c035015633fc32cc06d1a250c4634a80c585164ef444a40ab8176036a01ac07b10f2031447688ad06220e2c1bf8385032e247c01a827503e607c4332865903b608ac9cf93270b860fe46d480d7015500d648f807b10f2031447688ad062206640cd803503b60104115802707f24e7c6d4838b070a065c06b84a90157129c14f938d2a4225f40e388f6806b01ec43c80c511da22b418880350156022c9cf92ab2a6902ae0cc819b032e022c479403580f621e406288ed1b4e0c4443c80c5123e24c421f80351b36098486487c30f1602ac49f49418076) (ReplayFast.packedGroup 6 0x354a2e3cdb91ba600bca0d9420818b03146dc886b1ba503b603b80351a4e02dc05e80350b8e1dfc0298019003601ec00085d900ee34d4015807d0ef6493c06f806b1baa225470f86270d7217ec07645c780a6006c70b893f00e201b42e3477f887e00d403b8d27006a014c05e800100f634d4974802b00fa1dec3bf924f108e014c70f86a1112a12746ea806b11e503b6076866c8be700bc018819b2a964a7c6df84691b4508b61168d9681db189c2f940bd9bd21f0405e806d1a9e0fe405b893f1ba2016400085ff00f64ba46f980ed1a5e024c061951481db17fc9ce80ed1bcd1f0605e806d1a9e0fe405b893f1ba20164000807b25d237cca098dc91a5e1f4c6d3944c89cf10fc6ff40bd800201ec2ff8035273a379c05e80ed8bb2107c5d78dea816f000403d800b006a012405b8de701da107c6f482911bd503b605e80b780f6000407680b709ce168e0cb8d2a89cf180400580350092505423640b7816e03b46ea40b781da002c01a807b0002176427385a30c4e1ae42fd80b70c4e004400985f386fe15446f845a38052016403e877b249e225470f44e7801600d402485d908da1afc23494150b6202c4338446d9c06107c70b40b78cda02dc33740398bae00e2202c00b25590a462ff941481db002c956800180ee01ec1c5838509ce000492f8ddd01da10ac2128b97123e37ec7018291001600a402280471ac235d46df8e1114b60a942e68d5300aa101403c8e2d0efa1dec6e992b10f2e4a2c0f58509060e03e40988d8e880b053c6e2429187f201ec0cd893f0172374c06a825704e217d46a98dbf10ca00bc928885681db0004273807b24be377403b838b070a066c0cb8e0b0062107c70d8e2707f211a4076893f0172376c06a8271053e55346d782411a6e2b3471c81c31c5903b62118e311c3600c41c58385001601146e78d7f1c72296c6ad82a500aa03b403c8e2d0ef6376c3cb928b0a120c1c9d08d9481db053c2848d9480033664273807700f6066c3e083f901da00040148031005e00b449f8dfb1a7602e42e482710009000607687c109ce01ec0008291080a17cc14883f9127e01246a0440589ce1f0400083f9080a24fc0248045008e379c708869b12a9101627387c101da0004148807b0332066c20292bb0b9200147158deb1bae17342d144059bce374c202805908da01f22e4c5e3285d11b66f395210b910a4603d8dfb0146066c005805300e601b405c87cb04e2552c6df807d19f6374c1488d52800303b43e084e700f60e2c1c2819b07fe0004236800b00a601b414f87cb08d234dc05c825704e201f44358dbb271617223e5cdeb0f96375a236c00101da1f04273807b08da17ce3c48dd700b217ca3c4c38b070a34dc06a829e8be71e242fa85f32a361f2e6ab879110d117ce03d838b070a17ca3c4c07b07160e146e88deb00b217d42f9cd372a360a7a236c0010b960ffc07687c107f2139c03b838b070a0a842368dd11bd637cc02c85f3008e090452d8dc7169d17ce03d84690332066c01380b903b6095c4358dba88db1014a90846d00aa01f42e4c77b26a6493c438930b1b6111b66a6846d0b470164448440580ee02ec23680d50be21a6c6eb805912e9000627387c107f224fc023804500e6172c076807b0b9200046b68d671af61f2c2348d830c4e54c435d8d4500aa21ac12b85a280031f041fc893f09ce011402385cb0b9201cc07680010efa1dec94192b1249e1e5c202881d25020fe449f80470b96011403b838b070a17cc152878f2516091419087891b76041c0f547898c1a303c03987cb1ab117ce05d846d0f9603546f5400187f224fc02280470b961724039807d000201540b3815f181e54c423687cb1b3d11b62ab85510aaa4ad406a8e2a81db1f042738def08da002c0248045008e03b405e86b30f1254c44aa85cb0b921f2c97f8dcb1b0617cc7cb8e451c020c8c98e828110da208c41387f10f0a1dcc15b800103d60f540a592ae90db20742838d468b93002c0cb886d10e24a0c9589353080a01f40008057029617246b1952d0a1235c22e4c5c91b7925560cb8dbf1aea173470885f10c2621b443892b126a64b940008e3f1bee052ca968d8e8f13121c03b80e28b93040c0f540ed89ce11b40228def0f8203b403e800100b2015c6b58d8b0a12059c6ec40ed89ce11b40238045009200446f787c101464d4c438895501da01642e440eda6a621c43be928307f201ec6e88dd31b6235ac35986270c0a03b497f8de10be617846f186d10b8517262e6877d256207ac42b839926a621c43bd924f0b9234e49858cf90d320924148878892ab36fc6dd8db90b961acc2fa861288db37bc3e083f909ce01ec0cc819b127e255421f846d1c0e383c03e877d0ef64a0c9278db325ce36fc6e981db10d2009c0368d4a9c1f06640cd805300b2009c0ed8db89c0f139c6f7895500f611b421f87c107f224fc03b81e30482383c703807c9c1f01ec236843f0efa4d4c94188711b664b9c2e48dd29c0f06640cd819700a601640138dd11ba623ac35992e710463674423954492ab1f041fc893f1bde139c03b807b0332066c05c825704e209044aa88570f8e4d4c03e800100a601640a580272a9e36724aac07b033602e413883f9127e36ec6dc86b300b217d403e877b26a6493c438886926164bfc4aa4def8f820fe4273807700f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2410d92768c0315b4a8945f38ada4074a8945f1a566497c13a45d38ace03fc1d181a48b9315cc25285928b8f0e0c1bc82768b2b20341e985948b470f248c94595a49a20322c5c38706f607bc13b44e785420a9404b9466893b15bc0d3446d80d64c72201c66b25990dc61e886850ea10c762c187530e9e0ecc33c945903690c261da82a904920f8c1bb830905290c6e18e8371063506c62c192a503610e2611381be866f0dd440742dd808a020ca23422d80b24c2a097c5e1270503b616f81ea818b002c95540c380d20342001c1c51949000606180ed01c603b400080c307160e1406280032a7e0a92001c0c501da000c00080c30f1601ec09783370d7e1804116938d0c02088c118878b19fe342c68e828d1a26343ca198d110c02345c1bf8551071215541fc893f008a495468084f705f6347c26282dc866f04bc00080c30006345c685878b00f6346419b8d1d0d3617c468983f9127e17240228d111a0210849b64337825e01ec3038d5e825f000406180ed19fe000c68b807b1a1201746898d090f16342c2e487891a22347409782911a3104be2e584211121031600080c30f1601ec23480ed0006345c685838b070a066c00d800b00a602e412b82711a0e031492f8d11084202f46898d190f7e24fc9278d09053e22543bf8d1c818b030c06240ed8002030c32c80030002030c68b878b0aa2065c06a8d151a0a16542c580ed1a22106c406410986c208f2076c1990336065c1fb80492576009c0ee8935121608f40e281c313920d8446c40c39a36000c03d838b070a065c084833700ce01940438085053e030c1ff892b25d236a407695211496070c56640c380f6000c084833700ce38641c2838b00f6000c084833700ca0a7c042808700c6019c06188ed1bce354c6e98d8f1b520a240ac8a4a8187000c03d812f24be385c029807b084e355469a8dd51c36024c97480c31c3d0cde4438035273e036492f92ab025f386470b841b1c0504264438003033215440cd8197021200d406c8595101a36ac097802707f22794696846c825f065c4068d9f1a920e140ee950712e60a246ce41098aaa019c031851681db019c6f4400381da000c03388872a6503e60938d8681db000c00080ed1a321e54000807b000603b468c82911a2a14246818d0b07160e141c48cff25d23474152847b051a4ab428380731a420cdc2018d0881db0314000878b00f6497c6888d0b00060fe40cd8b9708d2035467f80ed127e02e4684825704e21fcc68387cd00764ac442b40ed80021e2c03d925f018a2e5c06a8cff1a0a34442e58d0b00060e2c1c2800b0052011402392811a02341c68e82a50d360a3407681eb01fa03e41f082b70fda1e5c284812f1a0503b60cb87bf0f86493c3f887f3056e34241ed81cf038a4a2c3c78d0f06b228d2062c0011c81000e0008d13000601ec0cb80c501da00d492f81091a5511b60cc819b13be27840134109978a385a076c0c5110e000c03d838b06fe0e141c4819700ca018414f8de91baa385c6aa87f305121acc3e780ed0fe22f1415a85e326ae4be492f82572a6a13a41028209046a0bfa076c08711ed031600180d9006a03146f4806300ca375469a8da91b2202de2fa80b6818b018449840038006386a05bc093035a224a001c0b7000603140438620818b000468940bd8076175c97840b7800200d405b803d1a2502de03d80030bb24e7c30c4003aa8201ea000c07b0332066c03b8001016e031400180bd03ba03b435f846d07ee497c694802681db01ec00080bd0c024b0a05ec07b00024ba403d80b7018a000c05e8e2f2a96502205ec07b018a000c70f80bd000201dc076846d24be442c01a805301be01a424e87d326a60424015802d1a49127644a8dd4821335e471f8d9081db01ec05b80031c3e02f400081990d7e552c2f98e031baa016444a8e2d0f9a052c9588da902be05ac6bc8df9110a04645f78e21059e37042e981ea800701dc001803500da03b406f40038002000c02992ac800700043ca807b07f202dc49f800107160e1414f877f07f202dc49f807b24be000400194250211000e03d8003006217cc6e98e051aa6030c708410987f202dc49f80bd2a420e141c5829f018a01ec92f838901da3c147128d311c5a141c19b8109083e354c6c78e1508f6100e1898bfc8213364c0aa8daa81db01ec1488000818b01ec00085d9018a1afc2d185ff0c3103162d180ed017a02dc000807b0332066c0cb83f9127e4e742018027018a042460883f9127e066c0cc802703b6139c018807d0ef6493c44a84df0939139e2738dd28213076c03b8551032e016402b8dd71b3a362c2848dd90b2a05b42c588d9126a242c11e81c506c22722062c3f9016e24fc062805900aa3532062c38507f202dc49f838b053e02f40cd81990806009c0ed810901da000403d939d0bfe4e1406244e7833636e42e384e710d5100e076800100f64e741fc80b7127e02f41c583850336014c038806d053e1dfca9080c51b2e09c411b80b9087e1e44018807d0efa1dec941924f10f6100c4a5859d042635346ef859f0d6a11ec33f47919b1e374c7088df70bee4c223bfc5ff272d031624e80c51c0a252c0188790893b066c6e58e11005e21ac03e82570efa02e49419422818b066c35080c504ae02e421f85c7112a1f3c3e9884726a6127403e847b0062) (ReplayFast.packedGroup 6 0xdb46d54f798dc23de2147d249100220240d7828f0629470e1de91c2a4ff1a2c96952738eca273223cc22d260e11e2782d2731e0a3192939c6df24e503c6078838c9c632da45b0833b16dd0ca67188c6481e30ca40784dd7830206fa5ecd3230ea51b5607f8c5c852f065c9368dd681e303c414b42cd86be07d4046823c852f1b541664269857a0e6c12483bb052e01fc3f187e50a821e943ec8805035209a416c831885a70e6c2b48bd885a30b4416981a8a4f701bc94b5279888a1d02939c6dd18b9496e15e8f78a4b30e441725255a4f2464a8f5c2830629470e3d988051aa546de12483990ed1354e15e833d1aa5464e1ce874085af003400e811e84d71f643b482d704d5461e3b28a1ea1ef0ebc1c6507d820e3ef2830c2750c4e1794336505181fa04647d54f7987363de27cbd07b20fa1a3c83c4f799c02382a7a8c6570cd2254a6cec3d3032e49b46ce87489e1f0cf418c4d9d8cae3672782c6e119e533561dd8cd49c8b49f442a47ab90aa0eec15e87aa9c070e6c07e8e0310a93906384935e9c7f0e6c705927d1c2137e654e8df901fa402c37ac6f51f59346671f8d19187938fe1a4833f18e11bd69a486f49c7b0b2c19742e3857a0b8a71cc6df1b7d100e1d784029c6f1b643a04e3388021352718c33b192108fe0ed81dd047d38ae36c87449c03041c7004dbb8a3e36ea714c6610e85389e12f88089017535c4054e25953a1d945624e238eca2cda710c0fd1f5519361e6864c9c3f0f04a534e1d820e1b841724e158db2385268cc343186527ee1a483e285a70b6416993db04d10b461cc82d08c0352ec68c8600853727ec3d3409b8536026a168c7a30f5220243ed837305a209a270dc25906ed3866164838c9c2f177c1034e1583c60b8a709c5df04f1384608394de9c1f1bf49af4e0b873615a408381a49c0f04949af8cb29c0b013c9f64e038f4e1fe41704e01a4fa0b926dfc56f074636fc24e4dff87fa0fdc27a4dfba702203a6fccb0f153a049c6384df7875a34e26f9c39304d5255634389549be33a943578ea89bdf002c08d4de9875a1bb42bc874a9ac30f3c1f54d139a2637a2663cd610a5e14a46634d61957e14945534d139a2635826f4cd1318e1379e1da83e29bc7177c2ed83009bc3077c0ee82a09bbf454c86c82671e1d37766ed806f053d376e152829f0c0e08924f0cd3b13c137662bb92b884ab1d74563409b813609526ebc57b259a19546ce4dd5897615626e9c7b313f71e7c0b949f793ee27ec01349e193c232ea6e8c8311096112c2a284ca84db0e8413693370e812c6e1248b1a9b9f08fc1228065253136f66de87fe9b973de41338f609b9300fc08d476f841e08343b74dc780d205226e2c56901fe14a426a4b1b8cf62c6a6e0c633259936fe3d68d8e9b7b17842ed86c09b7704940b94db9869a23726bac5fb1ae936ce25d851682f347ac0bc4dab8ad236aa444c88916dd36c62b483951b5703fc0d24da780c2019414f4da3870e0bac13b4d9da6f64b743018d409abf0eac0fd8d5e9b33004c012811a9b2f0eac37586690e8936466c887b29b2b0e8c92c4d9385860cb26c8c79f02ed363e45187409b1706fc034924c9b0741847a8829320f935e61d58d789aff018c0a44d7b870e09d26bcc1fd0bb60bf26bac5fd0ea135c640087a29ad717841804d638cf21d526b0c3451539357e01e82749ab70a9414f86071ab301941124d57a30e460c347918499f30f4467c4d5587fe13326a9c127063135363ae8c289a9705140de488994a60d045b4475787a62222326c7090ead192e80e81a08b3f19342cf864a9a8f07bc13c4cf98d121a1c67c4d458cca09e2607cc0f0a8606d269dc75d1a75350693281229a771d9467b4d398cc24b3269ac54d0a2d34c602484f69a5f06140df4d2d83c233ea695c447233134a6939849c9a4f093c1c64c0fa4921f846078808827304e498d4c1184923042692c12526bd348633d8cac9a3f0664162925a9a3b078c17d4d1ba8fe34663ed87a89a2f15f42ac4d158de20c02689c34d06862a3a688d503037d2226444806b2499343e40b8d09a4924b5c6754d078b4e4ea2681c0a30939340616386d699ff255c4ad85c2943f287c51185c299f70b140134cf98756496c93682c70b852c6e96b83bf16353046a6187a2981f0a5418681ae92a71c1c4a94bef85422fbc1524bfd87720ed45824b4f876e2d3a5f7c06b04492f1634292dc975f0da45cbc1ef04812d3e1da8bfe902b20541814acd90ee1f0a52dc38d24da093c2e14a4b83fa09e251ad25103d527863ac8cb893bf4dec05592dc92eb0b9c1c6497387a61d5a4aac6890b85254e38185c292971d7461e493f877206d2498c127035d247e343941c9217093c31848f7875607bc2c5830283ef07dc1224815870e09f23eec8150fb923ce0f78244910f092c13b467f8af619fa442c05912a521ee1cc94b68f7b01bc3de4871883a49ea436c41d25f903b62ea80ec90d70f34a6d4869891653fa432c1d12a09215e0168e3e90ab0e6ca254847875651da23cc42d08f1208e02e93728d9f1ce4367481d8e722152407c39f0c0112761d1849c8f97176482847c1875253423cbc3a129651e461e2924c8e3b46dc387871d0e3646d23c7c3f9127d1e2e02793e88f130ea4a0b477f809e4cc233fc46308aa19ae98287488cb30f1491f421b87a2)) (q (ReplayFast.packedGroup 6 0x44b41ee868d07f244d48fe805927110b66a8e83f707f219ac76a944d273a1afc34681e7005e13c4118912d07ba0b647f385d7159a47ea7f3c3f707f219ac76a84f1046244b416c951d289a4e741ee802f0d7e1a340f391df0ba22b3613194ff03d513c6335951d07ee0fe476a944d273a1af435f81e707f20fdc8e3913523f647f402c82632a2a225216cc2cf2a3a0fdc1fc866b1daa51349ce86bd0d7e1a340f3953b06720f7416d82d909e2546c8fd91fd0e7a189456644f18b5a16fc1fb91e31fce477c37b84f10de6098ca6a8749075e2522a26c3f707f219aca928ed4a73f079c1fc90f8a73b079c8e6c3f922d544b60f383f9233d079e1fb83f90cd63b542da85ad0c320fdc1fc81e70e6251320f3c66b08460fe41fb951d1daa1af48e691590d7e1a341fb83f90846472c31285b50b5a16fc30f8231046e1c8c89690f1239e016413181e70f9a225276ad39d085a108c8e4466b9daa5474a9d83fb07fa54cc9cf95450d7e14ac2928a150af219aa566c5cf0076098c5669506aa8b0fe41fb9544aa6754eca998a290eba27341fc953b273e14bc39888dd1d6655061b08938aa6714ac9cf551daa3a54ca0f6c03b03d94e7e1fc8ec29dab0fdc1fc85b50b5a55049cf86191da9287650e8401140555062d685b507f255041fb83f91d6d551675b953f88423b12a9dd53f2a7612aca8e553faa760fdc1fc85b50b5a54fc75b954188421864762553faa760fdc1fc85b50b5a10b42118619239154ee1fb83f90b6a16b4a99953b2a6a4e72a9dc3f907ee4e7c76a95330b6a16b4a9ac4ab0c3154ce1fc8ec307f20fdca99841f238d54ce1fc91ecaa631b74863552f8ae65402a96c3f907ee424c20e90a4aa4b16d42d68618aa3b54741fc83f72a4954a62128ec0aa4b3adc20d8ec0aa3b108ca8e4dff8aee37faa90c7a7109a1332a8fc3d30f31282ea8f89f30932282aa8fc48b092627faa8ec3f907ee10a48e2551b8b5a16fc379951b00ee0fe41fb8423289a1c948ff551b93de1d6c4f246498b4e16c433845a1904616843244b5f96be03fc526407d80aa10ac03e41e78ba221d4958864703ce1cf416786f2a803500475154178dda505a4a0c1c5039e28c2263c443128113162628faf09863ef2262c4c7098a4272a89c5d12a0d4cde81c81ad1f0d253e99b894e9abb35f46ae5469972218445bd54458aea544a3c7c04f0f1e5112188c0590621184e30993ca88b717d4359845aa8230a2c02c9410a8532dfc5bc86e316b9184e025942888b7184c22d94688b3f1cfc2cf50dfa646437ca8cc1c3039e2c3aa8bc3db27e92d163048304894711042e78b450945545692880bcaa270ea43a3550d90ce0acaa83c26325e1541697894ff90ce0ae2a6fc59110dd536e2f3941ca9af046c9378120a98717ec3038240a6d74dac27e54b787720e4415e83e3051e205aa59c0ff053636aa58dc0bf1635529e1e281bea93b049c96c833d1ba507b62eb81ec89ff018c01f84fea8ef00bc03e546980b201f2a33d361053d51368cf919708463acaa25d40f0d1550e62a9854f09e92f7e5ef864319b550de55980a914c950be2bb84f483db07b42034def802e37ba5a5c63f1695068e0d19423907e163aa10c3a90e8934461e28d10a83b15c4298924aa83736549c081b2a82f0b0c1a99468a82b0ea469c54138caa5072a04c0bf28b1500e1cd81a4a80345b42129158923f094c48f40ed806e03b29f6c3a7263d21961cd88649bc30e2c000863306fe09ea3f4c02f00090c263f4830889cf3784273400980b600222f9c39f0be54fa60e381d111514f8e9f180b89d773aec20e8ed4a7cf0bf4a1882faa7c7007408d53e1873e069a9edc58527b542be0e990aea61f07ec98753dd802a002c05c535b82164d6a9edcd7d03a62402195c32b0a29205640a840ea7a74e7476153bf875a1d2a9dec71322fd3be62238ef8a76303bc08d53a183b64e82988c3a5262112de30f937f0bfe2eda087c4b7021d4ea621291d2a7130a2c9c44acd959a191a9d3c395034d4e769ce91f8a743077c13b539f9d864e7621291c6a72f157c2ae8ca2a72718cc000535b89764d6a9c5c61525314d962f093650ce94e262fb93a6a70b03fc0b94815809e20526d1c3ab1b45182e1d694550e950e26305887f07114cc60ed9330a707104400885c2a6e7203c56e53718166009a087c2c5021d4db62d785bd0ce94d6e16293e0a69b169ca8b4ce787024c5a271c4e319cd4d2e4b983d30a2606fa52dc3ab14b54cde0e99336a15f071c47e5065a0ee42bc83290b91eae21b484b4d2b9a5646b29a3c38101e94cde0e38acea663077411e4ad183a62b42993c3ab286d4c8e0e381d303a228e298ec5e308194c6e1e687031c794c3e0888050a61b00d42ac530b8f5e06ca4bac2ed12e94c2616193d2a60b063c1798192949f293c1a18a50902b0eac024804d10294c0e2ef937ea5ff1b746df52fd8ac2157c65452fba4924b6267dd26d19f60e32974c06701c541a6146828920d14b9e2d985a70de14b960f79388a5870ed418b52b58a5a4ad295dc52b0a423262686cd0d10114ad62908a9a95bf190c1d08adea55f005c0058120851f0efc14752a78b7e16b437b429787a60a5a950c08f01c51806054863f0c013c7e78f819d1fb94a7e57281c314c54a5e2bc92d50e8d1e7629481730f361e7440087a50632) (q (ReplayFast.packedGroup 6 0x28544f285271c6525f60bd89cd133636e2487c17b139a243c464839500260094010801b1272288c49589f70ada06943d288190b7616d42d685bf07c635a44be82a919fe35be1d7945e9ad353dc49c490f92720edc1dc897d178a243a4cdca231272266c495c4a90af624aa4cdc8c9004a004c6b4899b1ade285495381210dc23ef26b7ca2300260094010801b13ee0fe46b783af12b602e40548ef69adf24e47f38a230af2232400980250042006c4fb87490e8e198c275895b017202a47754d69944640e46b48a15022a43aa6b4c8c902f627341ca8013004a008400d89f70ada06943d3884d12723f9c28f8a230b7616d42d685bf1ad233fc33189e5080238ac26a4d6980260094010801b13ee095c05c80a907ee3bd420089e49453382ca3e84ce8dc71b8c7de4a2382f63e1a4d7c48d296924e6511817b24e513162628fb482f716d42dd893902f649fa49cc3ed1e2600940098939023206247f3493987da3c4c4cd8939135e0af4aa08a2892730d5449c4bef8b5a16fc37986f70af2198ca6a4a2987da0ce4789899b073623245148d6905c928a63fc889d0ffa1ddc46e8bef1e26266c4648d691ade3c9c6ca88551452156ca6a4d6f97de3c4c4cd839b0c66198c514856f0e812fbe1f6833902f625f4789899b073623242d680250026256c104824912720d841aa8119135e0af41dd8bef1ad20b943fa87fd10121ddc2a08d6f04c206a26b4c3f707fa1b6436f86e11452420c50a4bef9ad25304170417b87863c4c2d6801328ea0fb41f5895b04120df41d48a2917de503c0bd4bef878616ec2da85ad0b7e0d841ab8bef0eb21a1450f417b9e26266c4648025002604640bd8fa71f5609841318e389fe31a141524f13a75e24e2464cff111ba24e407e899b275e27347f880f71e2643ac4645039875a0e947c3cf8714513fc67f38ff120723574838818525bd43ee1e9923ea0e303dc87d9071031943ee81c8ff1027a3572875c3f707fa1bb4841c57909f940e67f889cd01ee40e4838818d07f242141a18141135d41c60478938a07340e44cd835f127140e67f38533059e16b42df8a150dee1b841fc90aa9fe355041f64fe7807227927c3c75d139923263ae8a28908f162c42348a9919224040e788a89e4f05ec79388dd039e4fb44e64f2783a607449f688c49e27285407f88dc8347074407f81a292bf1d8c4e94951891626fa496c039136924ae1fd83f729f523260e281c31189224e4ee89e90b7616b44f7866d0c7601ec93248678aea13c61fd83fd032e156216cd47b05b2527c278451ba8964b72278c03913d226d43af89ee85b30b641f643e587ca27fc321895e87cb18ec31e895085b300e416c836112590b6601c892d00722324012801306b6262c08c80fd12564a9c4f185290dc240020f3d16f21ba099c789403989e20b641f2851b0b5a079c2da886700720fe430c861f0d1a1afc35e823904661cc48759127229a468c8d28263044a0a2ca8644f19fce0f9601c83f707f20f9439691c887cb0b64433803903ce16b41fc801b00261084278809101ae0364852916d1f123c9c1f2913705120ac487d8235234205bc46288b726ce4c4410442b184c20ac486443e587f23c9c8b690a5045e08ac8d090fb02de098446288b3074e0f941c1827489e30fe401c8421112613c48d048938072108416c81e707f2429406c808f112513c6398803885b300e41fc82d909e2108420d91ee85b3079c01c8fe708360b641fc8f869fcf16d42d6861f03ce023c1fc83f703ce08ec8cb88670072424c0b783ed11893e1e11d873123392b3611d861e91270fe4793801b082606747f9451b83ce08ec28d486780720fe44338acd0a36224c792c3dd07be41ca717ce2f07be0f848a54e2fa1060f748384acd959a10841fc8e2e90cf00e40f383f910ce08ec56684211c5f45b41f090a4959b0fe41fb897fa2b20f84849492b87ee0ff49e7486787f2219c449d14d07c24212433c3dd07be0fe4839451b8026079c2d683f9108a4dfc28d44f187f20fdc8e4842723890ade1308dbe844b098c05e417ba7d2548a01cc1e707f205ec01c9135045e467c119822480730fe41fb91c702f6079c27890f90072467c11d916b23f210742fa91ed01ae03647c38f250cd6208a01cc8670d1a0fe41fb91c709e243e42eb803b02f6079c0128013011e45ac1ee82b70fde4ac40f58039059e04647f842b785720adc13082891e4a034c7c3486787f20fdc8e385b50b5a219c8f6841d0c3247e2433c1e701ae0fe427890f902f6079c7c38867233e08ec8b591f90fe61f34958943b01b23c92433c3f922d60fe47c3889309e243e40f3828912fe0ce41fc80d921463c941ed826113a64d9c4af42b190ce0ac2449c3f90c2254948fc466ba4a250ea278c17b03ce08e411a83f9233e089639791f882f716d42d6861f0026089400d85ad0b6a0fdc1fc892b24ba47340f38091238e47e489a841d0bea47b406c80d71e4a428c7c3819d01263fc4449817b266d08962da85ad07f2089430f91f8844b0fe487c83f7238e004c00d81e70122052c2da841d23da036406b8f2522d6428c7c3943b0f7e493c3f99135033a08941118ff1060e0a040bd8fc320710b662da85ad0c3d079e1fb83f90cd63b542d685b50c3e079c1fb83f90cd63b54717951d0036004ca2686bd273a0b649cf823727de) (ReplayFast.packedGroup 6 0x4941d180ff29661bc43928fbc893700940d1817b0d0a0b642cc857109360fec480449b938a53b44ec89bf12e216b400d85bf004206ac05f80d10b2a1bc424486dd1f210fde0d1817b05b20094291849b294a0fdc29b90fb10c61d7425b4863901a360424481c512090fde0d1817b05b2224c1fb455b87ba42321fbc49b004a068c0bd94a50b5a16fc1fb88631b321bc496d855b11660da41b288f70d724264390909c91670fdc7174863804a068c0bd84ab21d9126e01281a302f61a1425582d90036004c01080b90935148e01281a302f61a14255852310c60f7c1f0914e90c70b64431889387f622a2431c2d90036008487d818b01a2038a291c025034605ec255801307ee008429180b9294a42542cc85710ab71d7450e89ee8a4700940d1817b0d0a12ac16c801b0042126e07080d107f70f4c9bd850b037d068e1c480248073148c0d14025807205ec0128a0b004a00e40bd84870b7616d42d683fb07ee126ca808471016a19bc4af883e893715ec4494039807200942ad848729da126c35486b520f5156e2da85ad13d21864a9643e581fe3baa01cc025007216ec2da83e52896121ca76849b124e49942b885350ab6121ca7688630eb22462431c8a9090e54bca7685ad002616fc01081c311d2233c46b863b289e1b7405c88b301521bc479e455b9226070c471449b8b7616b4319866d0ae60ff6000926487cb05ec01288b70ab6126c40640258072218c01283fd12560fe449689390ae616441f291f09273004c01089510b32129c05c492d8aea24b41bf8748920f252440789ba87fb218c2dd85ad0cde19c4012892b094e53b2012c3c7251224e41fe83c710c600e42dd85ad004a004c01094d712ca19bc48385730b2202e41f28f311ff606744ad49658b7616d44afd4510d15256e2dd85ad0cde25442b9859107ca42ca4a8c5bb0b5a19bc1fd83f724ca11dc03d83e587ca28bc4b2863f14050ff64a8803907fa15e49c994d492a3241c2b88939912605ea483c5bb0b6a4994345837f2219224e3b1875b145d218e449817b0ec6218a46ec001120e367a449c863007216ec2da83f900360fdca27868b07a2092c46e8591094e49941bf80350002036406a8633053e1d2413b8893258a1aaca0048dda9da2372496c57524c924ae41f817a920f1a9c6d748dd8eb21d944ec486391ba05ec2dd85b50d160f4443148dd807216ec2da868b281e244c4838591086249944e981c511b9249e2a88598920f092c1e8940f1226249c483829f28ea1d4c07189d3220e071484383dd20e9249e00d803524ca15cc2c88926920f0354483492793fe16ec2d683f70aea19b449381c5289e274a493d0951df242ca483d4ed145e513c3ae89d291bb0fe46d443fd87f60fdc1fe84db09c6420a300c39f0c0122de2dd85b52895218e3b3875b13a64a24517483f8ece257a01cc2d902f600e43b189e88afb158c27e4561aa5a0fe4850455b838e244a0bccdab01fe05e225bc3f907ee27bc50e909288270f447f843898ece156c1e392890ac216b42df86f3071206ac2ad83c7096e12a400d801307ee00841f694a9017215f441692d30d0a034406d818b082600e427d89e3101a262c08384c48afb156c9db837f071206ac2b084b70952156c2b188dd0b0a4b4ca7b92650cf225a42be43898ac212dc2ad83c70b5a006c00983ed29524a241048939178a4b749bd8659121e0e249e686bd06ce035c1204561a84e156e4318901136a14ac2b089cc89fb074441f44b792560f1c944892b09fa12dc2c2853912a113f61e3801b00424b4c1f692890cb21a1406880e30316254225bc92b078e16ec2da85ad003616fc010892d096e20b496983ed295249bc944861f0d0a1bcc36580d10cea038c0c58dfe896f24ac2d680250036004c2df83f707fa008425b855b023213f45f786f3282a02e401a92648ab7509c49544b7925624b49f4895b11ba16142d683f9004a006c00980210ab615e42bb92d329ee19e40688969074a4834a68814906b651cc25b851f01221b2c2c780df0c66217442f80a3249220c445b890710d2241245bc95b116e4b644934969a7d2256c2d68025002616fc1fb81190de613ec28f858f10ba217c92487a5127222dc4b492d925ae4b6c4d3496990ca25a2496c3c70b7616b40098021032e547c93293ed121e0fb49448577017219d407286cb1bae08ec1b3492b93362404431c8dd137e1584496851f0afe1d6c4ec892b25ba26ec33c8435279a02ec241877510c6163c0e890fb118915862b0855f13b224ac4dd499b91ba266a4e6c1ab137e15fc46e94f712e24f6c3d7c7af25ad266e2c283f91afa42824adc57f0b02241a41fc58f107e21923d7c7af0b1d254601c8950921f0f340df937b064a0fb246ec8dd1256243c247892b12a31d6c4f749398eb6246246ec8dd13e6123c4ee48dd91ba0f1c2459289121f1d6c50748dd92a226ea468c0a327c122de2c088cf116e2344464d2d7086a02fc245945882f723240bd89cc9193243c46481cf21f62372487c3d51aba23264878013004a008400d8939144624ac4fb899b07ee0ff44be895b017202a44f288c90af24b8c50ac11909f92326464802500260fdc50a811b08023bb24bec3af0cc61d12487c17b139a23241ca8013004a008400d8939144624ac4fb856d034a1e9c426899b11ba1b644be890f0af2)))) (q (q (ReplayFast.packedGroup 6 0x439c86b86b10cde4db49fa84a90d923da426f90fe84b325846e989450ade0af436f9254833f16f42d78011003e067c6eb82df04b2098416a86751b1f02e477742d583a2271472f42598e423f4a0cfc5af0b821bcc000926d071e16dc0cf93c722e5067e2d785c10de607740ef825904c2398c069829f1cf20b5407e88e5117a22d40cf87370776204c6c74e79a00a3f347a186b127e9398e2de85af03ba3cf47868f3b0cde4db435893f509523ba436484df1e551bee877915304c23c8215bc3a50b5e17040ed86fb1cc6248c49e891b0de61b7c15b4e6387da01dc1d2838f07aa16bc00880230b82076c19c823b06c24c4c3798e631342250c45c89890a5e05e44c982b70eb61c844cb853121710ade83f82b720b9398e2d785c10de6076c7318e7920fe3ef482e80fd04c236fc4724e7983ba076c6eb80fd1f563ea47d38fb704c21ac477593f501a63d02731cdd31a533ef43908fb68df70e941ea85af03ba004401185c103b634a44a1891b047a090408493130de61bec4574d29874a0e3c2d781dd0022008c2e081db1cf208f4120810926261bcc73183d51df234a475a4ef991ca1bec4d04e638b7a16bc0ed80a31ad2398c0724eb58ade0f543a08dd70df61b743ad899317a6265a37dc5bd0b5e07740ed86fb01fa3eac7d48fb900b219bc35c868d27123eea73cc3a5071e248c49e856f1cf21eb445186df232539e649e856f0b7a16bc0ed81a7101e028c6b4892f01ca12a43374e638d7e19ba084c1dd03b6042272fc9970dbe289272cd0af2a71213e08388b88dc707440e789c882df058472c41638dc6058c0b6816f1cbd1b8e3718eb502c2398a371c84f02be3f6a0acc1590dc605540af8fa08dc70564731814d1cf105660b1816d02b23962081c8c113aa26142d780110046170437c811f1382040c37148e991d2428a739c5bd0b6e1d4c739874e9deb023c9984eed8db20b92739c3d10d1538e62de801f295938d67308e339fde107c7f248798ed221e2715ce2b067a0cec4604e2b91720d044c24dff934218f44ce4a2b8eca28aa6f6c9430dbe25826ebc8b90dbe23926e9c94301fa22ba6dcc6df127936ae49e875d125136663b389349b031d644b04d7d91be18f44724d699aba416c130907a9abb099c13290529a5b26843708a189a231b744c94d038ece1d6c4ea4cfb857a3c3a327c64f0eaa0de41c187490a9e18c2276c95309d933e6382874e97df0cec92d4ba1891a51aa046c08d03e208f25afc6ed27ed2d6e10b92be955b1614556944115652ab624984991559296e1528419053d29361e2928894630454a0e49f393e61e8a517c253282528a61e780cf0375288e3b38c72943b27743a94a0f8eb6324a505c7050e02170a1fcc24b251e0a7c93583f904e9280e294834d296513e61e3875289eb13e46f684f493ff100422441b39ba606ca4fbc3ad0e8d27ce92492d693df15d43a989dd0ea927a6a0492d693cb15a40838a28825b00bc02c812d0429278e018841f00b254da4eec6030e92189c09149d98fe64c1c80449d38c4e18142e149cd80aa50624e2c57329f126fe2c0930b0b1d26ee31480990879004e0098d10936b004c9c149a78026296a305c0130c15266e0098d2c9317004c67d497180264a5a4b4c0131ea104e6009813892ab004c4aa4965802633e24a9c01312a5257e00994b089cf004c2734419802610624adc013295d254600995029293004c9484939802653f2496c0132a1d24ae0099454924f004ca4d49198026521a489c0132629241e00992d488a7004c22941238026048a2e1c0130b85009e0098026920b08dc9814901a55616c421e48f7a55a002c9c748e99d0a108c84948e389d24af246bc043081d233e33b932909ed231646288cf174218ec5d348cf8c8618f462948c598aa2ea431f8c66916f0164a3b4025804a4a7a459d1b71031173e26f80e289431a9c2e7803b04c61282454c6e103d5224ea7294651899219e259853109e9218e1d180a9299520fe1c3837d05f516fe130929c82f705ec71a81c515c916ee00980af26e116d62da900b1d02053c7d645b59f3a397c0a68e728b5b16b45288349149916b61a5834d16b5158607e8b5e87fb28c40e28a5087f3004c2f284188713004c98d895485b31c4c90d400395a2000c592417b838e074c56e4025838e07445194021811e0d7c1214013907e0b6429a801280372134419401387fa004c00d89b50eca27a200dc01b02f60b642da85ad002618641fc85bb0ac236a42c8926480370ff41c4401387fa16fc00d84ab0026038a00dc0250027004c00d802129ee4b7406840258956038401285bb87fa004c96e88a8804b12ac2cc8575004a16ea41fc3fd0b7f05ec1c4c389107d16ee1fe89bf0eba283a2cac3a3035113c605d90691b050d3e1a787c0896f0e7c6d5449b878e1d42012c0d300490ff600992d287ef10ac75b41a387824a22012c01307f242847aa847b2151004e0d1817b00260094252952f0ae618cc1fe4013896e0fdca27849b07ee16ec2d68013004202e433a84f08a471b7479e44f1804a16d42d680e507da2b3436544b7834605ec2558024893752f41fbc3f71376068c0bd802500360084255868512e226fc24d84b71202034496b87b10f4a241ca5289d91a06038225bc2d90a3e16b42df84f107a6219c87d8571037e27644628d99138a) (q (ReplayFast.packedGroup 6 0xb420ecc1d90edd0c2640d8308902b4c7440a4a1d8746384250cc0331c8527ae1de8d52936b0ebc6ce49a1a59228bc505499d94161d4a4c9c3a9078e263e50e92d28a47148c4b543cf879e22b2291c3af0a45263605a8d4493130f441c6495d8b6e16bca9a48bd92ba22f43ac89d492bb22f44e744f189e2360c7ad828b1e9d24f64c280110046414446048ad92ba22b2475c929038a23aa371c93d0dc6230211fc5b70b5e186411f496b8a3625ac4e783c70a3625ac94489ce92d71d8c28d896b297a27224b5c575130653b4a4f896b1ce5260e2ba837f27261d2228dc5bd0b6e16bc2e087650ece287ca76949f0a3639cc48885b70aea006495581c51b5225ae2818e388a3716f42db851a92c30cec15e92588a47198c9d041df83ba077c291494383c2076c9c8493b8eca24ea472c71521151d861ca856d03490b5616a89848a470f4429142d5833e265c3b089a0833f0f544b088e525b6067c1b282d491cb07842d789830b8214c437889610046004408d81db06060de44c483392756147c1ca88bd12d61d4c283850b0956250c3ae88e513d603fc7198178931316bc00880230b82076c08d8d1485ab16bc00880230b821bcc08c941d04b20b524c1d47b117925ae3ae8a1892c353a445e495d839e071445342d585aa3f8a4abc1e103b64ed24a2c35116b5250e0e781c5037e229a49ec6e303a6236249acd691df6357449a48fb876a0edc47d83cf12d524d677882631de5237e3b3895691970aa41f148b9832e22e2457c8af11be0f4469c88ca9267255c1548978924b15ec71448fb87720ed447d48cb919622d4491c2a90be5246e35c8240922b049c469c52929650f3e0ee81df079e397a45ec75d145522e61e9926c909f1d9c3ae8a2485ab0b5442788d285ab03fc07e8992856f0f8c3b38b4e833f38ac4c189a3068e22f2084c1c302f103e61e3801103be00640f0801f01f20ea41c68001006a18cc96680b881f316bc2e0819f02120fb407c82b7074a246c379892507aa16dc2d781db05aa0e3c06980d9159a18cc0ee86cb1afa22e407e8dfe917339e47eb42d5924a375c12c873f03b6268445c80fd0ae20b540e189150f22035c2cc491b82120fb415b83a5124a03e40cf85bd0b6e16bc2e0818b06c21bcc491825909f6246c4da49238b5e170437986330b6e076c1c780d90c3e1b2c49e863d1275246e15b83a507da04242d78011123615dc9d5491b8b5e1704379818b124a16bc008924b27550ade07c83ed0212067c31985af0022077c00c85c103c2007c1c685550aa2155c01a80b901b211bc48d89250de60adc0c593cb27550ade0ed892f0b5e170437989250032065c01182b7126605244918dd692670d544c4492f9b36098c6cf49239246098c6b3814d1b11248e6b6814d1b19246e008801906b60d7404840f987da077c00c802303c2246c1ae920d074a22bc4a2838d032e4fec477814901f1246e1f68109033e18cc2d785c112461a343798ded124a246c11d83610d96374c7de8431133924960088023030e0462491cd8112b922e60ed89a10cde2892455c34b01fa3f8a337c0fd03a20b521c7c38f04ce0994873438f9e12098c78c4109833e0fac1f683a5021224f448d86430c7a24bc49d875b299224d2084c5af0022008c2e0810926261bcc1ea81db071e19bc6e988ab20fe098c82e48ab8022076c00f88b91d36439c0af826511ca35f4784875b115602e245cc011003e099c1318eaf1e32057c05c88e51afa1d6c455d4c911b119be7e38fd71cd617443558263005e54121c7c1db1bda375c39f89a10dc203f450c82d5131e2f4c51242d59f56098c7d342b78046004408c81db1bea36146e682631ba5096669686df1a21067e000926d033e0adc1d2838f04b2042449181091b720b52291c68505410b561f6835702120ce449e89250ade0af43a0889d0ff23844499865911d6071c5e9893484b30e9445c80230022046415b83ed06720e3c1ea81dd03b622ac120835512c2148c12c82d511ca375c45e856f0e820af444e87f91c222f4c46942d58b7a16bc16a866f26da1afca6342d581fa16bc2e086f30022007c8038fd505aa09846c745238b5e17043798023002204642de801f1342250c4e2867501722634a0e80a90a46264a4b0c023002204642de85af03b6007c73189611286271433a80b9131a02a47834e6383ba076c12085af0b821bcc2de88e51bae435c88b8e9b21ce016433786b90eb24e2488d49618b5e170437981db01fa3f1c7e282d526d922ae1d28923127a246c4b088aa917322e415b4e5f819e0a7a45cc3ed06720e941c78e6306aa22e44cb88d91cbe28944d580fd0ade0af492a4e63926a0744455498f83a2375a0cfc5b70b5e0fb4566819e917307443ad88e4833f000493683a5071e0fb40cf898f117126764ab81d1115d263e19c85bd0b6e16bc2e086f31312061c0c594e3127a24942b782bd0dbe1d0444e87f91c2224cc27d89b509664f2a4c4c011003202424b0c0fd0ade1b7c43189c5125d22e61d28922833f000493683a5056e0fb419c83d50b7a16dc2d780110046023c1aa9313033e250c45c89890386074447c89970f2227144c780d301ae19d44c686cb091202a44ce944b1e65067e2d785c10de60004936838f0b7a076c12c819f12c2375c16a80fd0cea3f124b0c5bd0b5e07740ed9117222a) (ReplayFast.packedGroup 6 0x388447c42d5876e004401188b90276503c45a85f5075a04644b380fd07ae3eaa0f0c733079e1ccc309878b1346148c1d985b70b5e004401185c103c222f40ef933b12da0efc47e819702764b7c4d388c102320c9416a80fd06963eb23c5c52313aa0eec4b681df0eb2273a399c3b329510f3e3098523076616dc2d78011004617040f089d50e6622b41e788c1032e25b40df83bb13464dec4d386f3064a0b5408c86df11551cce2f781dd03b61ccc09d8359098e08f2399c6130c8b268c1dd83bd12da503c47e46138a4617d60cf884e8bdf17bc2fa89290a4603e22fac5ef1b3253c449d45ef9b5617aea2780f88b97275432189b68b3b072496c44fb89f6273c3b189c889f71d9c2de85b70b5e17048c344e18152346c40744c791d6023c45644a1876e0ee447a4469928e02a44db4467879a49b2230c6f112ad116e1d593088657340c42789c8861707cc44342ed8f16012c27d4291857a0cf47014213a75a0caa027c1fb133500b614890c505da0a44862802d213e013c2128e91083a42dc856929b2196019c21090bf0b96062c06c90811dfa1a6c9ac905f280e084c13087c320da1fc43068cfd060a3d72116d3610485013e18590ad05224314016909f045a3a4401885cb0e5a42fc284901900ae19142fa804e86170a4486286b1210108b6856804f215a420414890c50bea00b484f822d1eba137c865830b01ae1a6c77e8871216d08b6016909f052243142e5805d112208b2185c291218a00b484f80d901a642dc840886d1eb90a461488e91279242b2148c46920da0a4484890ad2102084c82f85df13e10a468568291284a4062148d0ad08d241b4016909f00621e5484088851eb9081605d80e2805b00b410290c522160a4482f9449217e4244a18872b21990a46102845b218908160169431219a0a4482f827f09d20812148c2910941081639390be805b00b4840407d8086062ca06404fa6c241b2016d0ad005a081482f85eb00fa3d7423390c51f7e4bdc959804f217e12cc3098d14809f17ac9e3860d20da4bdc2f78061009e14cc0488509046a40649a29090805b081482f807d1eba119c8628fbf1b6e3a44016830b215a1184215842d04fe4acc85b90bf09c211544374461a0da3a44862830508c2181486544618bea5042185d0ad00fa54ac7ae42ed8e5e4242102c07d1eba084c836952b215901f603e905f04261282087d51304c6487203ec0bb1f7e01f40168e9105da043a03ec07d1d220814176c22b0f1e42b2102c07d1d2202ec087d06d051242b423390c50bd6013c97b93c70c0a4acc86582a30d36043c84882050a121cca102d09120da119c8628fbf20320ccc0a8830b0e5229a486693570321043e0338235108a08141038b57021e244c176945c80fb17ac0278467218a3efc6db84c702ca053c0b39091203242fc2ce906d0fe61f4c9a9807d08c242da2cec8732159131e4ec84a1a0da11a69b090ac88cf3efc2338f5d210242b49e48e91005a4f0c836821320be013c956827f00e212f480c814f01d2221442b90910efa08dc3c990d31c2d119e3ca90ac88b70a4483693c321590ace07480c085234204109d0ad04263a449e490c5056642dc35982911eba137c865828b01a616fc77e429184263a448568291213e4f2486282b3216e1acc14487f30b7e1f3c77e87f124be0ad413180068567084c74890ad0522427c9e490c50b9a4a6c47690cb000e0a2c34d82630c4a116c7ae87f30f9a1f3c43a87f10c8e1d74159445b8426035c748429184263a441488f5d08b6035c85b445b85223d741098e9108b6131c696445ba15a084c7488067083a116a148c2131d2242b40338291216e21b422dd2ad21890a461098e910522036477e429180ba084c74890ad21921efc9278895045b4a6c8654213a15a00bc109909f045a431422d8423217e14243ca90191eba0a446ae8efc88b708b48628213213e175c0178059215a286477e82910f2a3d72116c213213e175c0178059215a17d421284a1045a224422d80070502432c69b90b6842701648568213218a119c44a87f32196137c7ae4467805e1f34958943b2a263bf492f8006842700bc02c846708d23d7414493d70efa1dec958924f2a26084c003859d24be501c77e4469a15a137c45b90ca88cf119c85f84291aa642da233d0ad0bba00bc3c385091f7e406442b814f0efa38b495890cb2776544c35c800685230a2485685d708ce544c05e800704ae11a411690c527660a4486590b7083e22da116c059084a08b49278d4485230a448564469887e11a44f190b688cf01646db87bf0f8e493c9a988950fe64f5c86590c50846107c85f90b70d7a344443794df08ce12b26aec03b0512432404980090f7d354e8568795279250cc06d4d45805e550a696c0d31df922de45b930717311cce39990be9a2b1ccc8484d118132116496544d78bb617643a1446188224eac230845509ae15625afc0412819184e1f782350c252b3e0cc89271bc12506702847287fb1d645b843f987fa070c4a08ace843f0f24125829f043e0ebc1fc8927033238621fcc3af0792092c6f092c107f12d6e1e88752925f24bc0004b1b8a662d7a431c56d10c52b3620e952894570aac58d4a258282390250fc531265926ee0e78db090cf15c4433481b875a505a3b7c5db2655117e22f89ba84d70e6413542d1873e))) (q (ReplayFast.packedGroup 6 0x23c626a856f0e6e0fd41f98759144253dca8f8a0712f624342a5d2d70b06152a408c56f0e6e13541fa83f30f4e204442a8999140e547c2c1890c8d17131c291874f07a2181434548df8a5a237a477c521121123ae29089c291bf148446a48d9891626f2466c765144123063418cf8837712cc1e982b312e606ec45ec4df0a3922ee50483f3117315fc23e48b7a79a22d606580c7004d22c63b3876313a11e3e1f883f507e615743c748af82724b7a41dc3f308fa20ec2c748ad8af216ba455c9cb28a225ea453c26105c121e64d989e713b650544f648298eba272a2b3c12525bd135643c84d5114e135443c85350ace20a407f8107284e22ea414c8790a6220a22b3c8790a62159c414c90910f214c429a88d50386135427c92db0a16141c4d48613824e403a2b3c4d5105215b443c85350a3e0fc41fa84cd10a21eb42b386131156245c36e8863289e23c2309c8ad11cd159e41485750ace184a456c6dd10c6513c45848ab89aa070c2e984b71156513c4b148ab82061352414c4d510f227144148903114f529c448c50b09f120a643c853109aa27144fa856907e2147c1fa8535119a03fc26688510f5a070c2e98103140119be03b93868c27159426a88790a3e0fc41fa83f30f12511431986d90035159e243859889ab184c43c8531138619bc4eb85670a3e0fd41f886dd0996213444e88510f5a135429a88c3105226e407f83a324f206a2414c4d5090e531a337c4d5090e53b226ac613137a184c26a88ff07f621e226ac8790a6a184c46181c30c26160c43c85311386147c26a89d70a6a230c4d9866f29e22742337c58307e619bc4149249250e4b6423e89a50cf2193229ec3bf0a7922163ac843090f3184c4428879293e1d644eb4879910a4b4c08183c70cf22f4c2cd84870eb21a341f98a0d143627b430885250cde21e4414886d250e245c2c1847c910b51bc309947b13a121e61f891f9238e21ce2ee88719aea1862436d3cd09be4d2a42dc4a721d919be1f88611092210ba309c76510b6184ca4f866e90d71044433485b8c2651ea427cb450a2d2116207840d00164fca3c9c3b7124519d66de874e8c2714c429a851f0eca184ca7886748f1f4f94266461391c2184c50b401b8892006c265478ba5be4dec285949e8e670e541a3901d10a914f605f853c8dc70f4423446758eba286c30988e68cdf1d7451646458dc22792309c3f107ea15a407f95211375182e161835310d514f61f98583254a06d226ac56707e20fd41f987370dba501440844d189a214f426a412d862604b22fac1f30c2e09122f7c8551ae233ea2f5c3c926a9172e1a18345067e29e22e1c6bf24e917062ba84630e921d0c1bc83ad0bce2f62231c463263916de1e383a90af616da2dec3d124ed08ae11580fd020e2a92115ca7b01fe311a108c28900ba084210fc22b16bd0046008821e8b77004456745b78022263a2d7c0111325148e008899c8a3700444d044ed802213b227dc01113a5131e0088a0a894300444ee4469802227ba233c0110b750e2600883888027004400944618022182a229c01112e10f9600889688273004409c43d7802225521e7c01112a50ece008895e865700446a042d58022256a159c01112a109660088948847f004449c41e1802224b20efc01112550776008892683b7004448c419f8022216a091c011120d040e008845281f30044091405f8022170a013c011004d008e02f937c803f062ca3d4019806e0aca008c5eb01f2077408184fb033e078407c81dd0206213c346810300220064011801f0a46076c1d692e31a72046c05c8943006a0ce493681df115e08fc07f8fab0ece24ca11fc7671421076e00880230232076c11f80fd0ece236211fc767132d076e29181db1f563e9c11f8eeb04c2237a11fc1db1f4e3eac2918011003e02e43308fb904c6237a0cfc0f903ba040c008802303b6007c4e488c1033e148c4a3896b04b224f408c8985047e03f47d38fb904c2198405c8eea84b3148c46080110046007c1d692e31a72046c4e080b908d20f9211fc8c10022008c0ed81190cde26120cfc9d501f20774081875b1391040e0cf82d5117a0b542d7801100461704a5594c90ae20cac081811b08c1067e16a819e83bb17bc11f8259076607740ed808f0482257407243b3833e148c008801f138a02e212cc23f0bde0f3c11f80f90bde16bc00880230b823bd49f8835f13821bc412c812120fa2612195c5bd0b5e004400f8947017211a433a85cb1df508fe07c81e10bde076c11f89c90ac63bd419c835906be268c4c2839b057a3de44e085330656148c4a383b312d6077c4d8896d0a56092482c8dad06ee09843bb81a6876741dc29589b0847f03e40f085ef1dea0e5411f835f067216f42db85af0b821d9c4cb82bd0656148c67f851b03be25e449982491b4221e211fc3590ece26aa07cc5ef047e148c07c83b3079e43ec72c43cf83b6077404782410aea257474b43b38a4603e437182d5a9e225aa11fc2d50bd639644568535047d0b5616a93ed01f10b5619592df26f6142c11fd47b117907860f085ef047e0b5407c81dd03b60f2c26394b9115908fe11f82d591f603e4322423f81f2076c16a8947125e119c11f81df12da0efc1e588fc847f03e411f835112d60ec216ac01100460ee416a88ef0942077c11f891106b20d4415788a70232) (q (ReplayFast.packedGroup 6 0x365c34084c688c315ec230490d87ae146a484c5190a2a04fc940490784fe09e245dc3af0a9a12e43a388bb0e91213e09e884f267d240e2ef86188baf175c28592de8d8b185c36248ff83323752477c24b1311175e1b285cb211104b62fc85d7025923ae4b284e68c5718ac04e843c8b9723bc2e588ea91fb148460348fb81561d52477c5cb11dd23c60f7924091df0d341a48a7691d72a241a58c2c91cf4cd462086dd187523861e986530cbe148a46fc34516cd236e2a6851891b347bc56691c491ab244c05048cd83fe09e2461c409285d22f69b084df24ed1b5e25c86d68977007425d923c916304fc45848bb8cd21bda45cc52d0a422ada164c2c921ed22c609b802691571d6c3b18b3a90a31d6c550411f802e002c08f48498dfa132a40ec21706b238f2325c34701fa192a3b5c0fb0ed6169436d84b10dfe207241dc67b26652046334865700bd201e33d8ba08fbb0af419f8f788f1f0b5436147798736069a3b8c53726810dd6200844a83b30dd40ec476b86ea1dc22d2c3750b491d361ba876a8c9f08e436546458ade21522c6c127137d162637e89ea8b0f1ec43d98769100a47aa27dc58309f514f61d7846889f719ec05f92d725462e82265d1c325b106ee26381ba88a31d3c67c832a8893128427d851487eb12cc2bc87430e921ba41f9c37906fe148ca84875487e3179c20643758c9e52f432788ab06ea1a0496943758c9e0f1c291864f08a2169c2d483750b1a16243ad852d07e20fcc45588e710221964a7b89170a7a26021f9c3a908a50fc622883750a421d8c2c4858d0c9e237c50b865929ee23bc502853d12ed0dd6403844906ea1144408875b07e2245c0e3853d29ee26021f8c4510eb615fc32785630cb24b74473867903a220ea1bac449100e16a42d3864f08a2158c1d4874d08a61b640ef85db0bce0dd44ca92d3140a19e42bf883b09fa071c46a865912110dd6228864f0ac60fc41fa83f309962124943837525a6264433c88b886eb11442b183f507e2132c42887790736191408385870f1e0dd4706872f05c91126455864f100e11442b183f107e61d8c3ee88b1284218cc96984490cf220bc94388ba916316a445585a70c9e0ea422984510ec6285c1f881df0bce267c322810703a2161c3c78d770f8223840c48e08915711443ad87631459201e455880708a21d8c50448ab900e121c32788110cb61d3443cc5db0d952046506875b08a1201e228864f07aa124c245848f0eb621e23eec64f08a227f43ad8a2d075215ec33387488e9b196ca10464f8c9e1d543a6864f08a222c43ad89d70d061a043ee87270cb6148a3eec45111621d3433c89bd0eb6275c4e188eb0fba11442bf85630c8a20ec4c3848b075a34e44dc47dd8e9a11440e381d111fe43ec461474d8ece1142393c57902461d0a327c4510ece0de422888b10eb6275c1e983d111fe25bc2288d391372236422881c70a7a26f2322c3f50c89152e25c8d0089ab071496b445188a213542a58a270ea61d3c9bd8379078e0f4448689cb12f607143a6864f0c4e1a049668a21140e1c9c4fc474d89aa4dec486854b144e1d1c2bd89f90e8a071426a854b144e18cc270895912fa28845038727891a14f2327c4d50e4e284c2288753078e272c9bd890d038a4b6c4d6874f0a96289c36c8bef1332193c0ef472789aa11443a983c713960e141bc874f0a96289c25985792a12114c327c6831199114626a854b144e1c2438289ad08a21444285864f133220445098579065612841bf95090246131ca85874286571d54a9383790656156431487488c9f13542a58a270c9e4b8c509464f89aa152c51383ad08a2144c28587050e9a1c9c26a854b144e193c428884308a213542a58a2707e20fcc33c86270d021d149668a21140e1b644fc848d1b8a11f446d858311551d3626a854b144e0eb422881250e1226b437e88070fba22f43a684a10d0e18b42a8897b071a0eec15d831906860d1449b89cb105a236a45ec4d50a96289c327d2d30c9e22f2455c13d12191f7626a854b144e0eb422885130a161c14393c4c703be1d141f885e30bb2473c8e387272391114626a8709135a1c04382854b144e0fc41f988f1142615a447e87dd098e20444cc83ad1b2e077c25089590e8a15ec1cf86330cb627e451080a908a220e43d687df034e52ec47d88aa902315a41cd82bd0dc20cfc083949310211f7626a8a130ad226b42a58a270b52189c3ee89990dee0af419f94211ef223ec4e547dd89aa1a04343897b140e288431686270e9a152c51383f107e60eb42508745259a15444fc838d091a368c4ac839f015218fc22587dd297523f626a88f114264b4c4e588fb09aa152c51392d313961c244d687010e0a1d943aa8a2106f208fc3278745098e1b643758bef133123ee26a81c525be2432478c7010e0a13542a58a270af223c411f8743024623d6340864e91e313542a58a27115a22f646689ca905325cc25988bd0379152e26a854b105120461f883f5020e134a2a5c54b078e0e8c39b84d51022236c0e1890d281e0f2c96f897b135a04941dd875327da1bf44ac951f0492266415e946119f5204626a882d126d152e2b7873709aa0fd41f9881111b619644868759144253dc503854b12f5204626a88110dbe23d2408c3a309aa20443fc88f125b626644d688f981fa0d2c93148f59332) (ReplayFast.packedGroup 6 0xe41f38585289e4edc01283a5038e291c51f8a37015210d424589ab8dbe2b7a4cbc1d107cd16361558249077e10d433d94c487cf00e41f383c725b61d4c382858d17f61d8c3ad8c1d183e0c744568bed0fba30622c6c99700720f9c4bd855f25b6267c4d4875b180230841de848b0b1a29d24d4c75b15e50f9e2b183e6934314b42c743e787ce265ea5e8038930f1d8c559457d8b0222b42968763024e15f466d49738ec6320a0d9c127068a06ca4b7c0fd29390c3618682988afb0d1407f81b287cf15f41f3875b0ec6338a1f3c57d00720f1c96d8753133e261c37e875b190a2ca41dd81270bde31541d283e706b62e12240c3a10c861cdc40780a90f461ea46df88090fb612022bec0390afa0f1c96d87530dfa265c45592df024a1d6c4b9896e932f00e42be83c70ea61bf496d89910afe1d6c4b9c763275e2e522bfc5810eb61d8c4b98c928afb00e44d092db0afa267c3ad8a468afb00e44d092db0afa267c3ad8997165e203c2bf89a58916508a4cfd2d313120f1c3ab81bf0f220fac1f6814326a2267c45a49a3811609022bec039284e513c2be875b0afe2f6a2bec75b0a5a2ea45ed848b0af9268601c89a125a619e4464875b157923262c088c89343268496d8dfb0b02268a4d0c0391342513c3ad8a66934300e4a1389a093474b5c96c875b1911268696d8581078e1d4ca2786fd1342132c3ad8ba893431d6c5da4495892a122c6624493964e124c590499f811607e430b8240932f14b452349798cbe292a317c62f087925669ee80da928f18ec31f8a66928b18ec31f8ae8926f203c5d941ff83ba204413d8279049e244c0ff805e85970b2c40845178a2e1452317c62f0719245e296852b0a422a92186c30d06ed24463b38946917712cc45d4733839e1cca0b4c6ad12b1058e0b181688d8b197c36248f9873623e240ec3c91039170e2ec85c291c324dc4f04327864e49ea03ec22f00f923361e489448ac30d6c33b4309867652da060c393061100de01b80c08933052c2b0431d91ea0eb415381df0a9a1d1432d823f098e340201cc76700710a9e1d681df0e8d00e601c82a71942123c64a42a7892a0a9a106c20d194e122c657420d8926126465040398ece0c7401c820d180a29ac575855f25b62fdc27ec3bd0b190c763b3831c866f1d6c63a431d863a00e44a88953041a0cda18ed2db09fa0efc1068039063a2334635852d024e158c4df48cd89fa083401c8337866e0c722c6c52d0b190cde296855f25b60efc2c089bf0b1e049c42e9249066d13f601c8b09041a0c743b18b110a5a157c175858f09fa217c57a87a512564dca18ec851152e0c7451c462d89f62a6218ec5810abe1d8c54f88f515324b5c05f843524920c7442e87050e02163c11f87272569175e126824f08790cde58092d718d90bae2bf8581161500e63b3803884fb4dec380870525ba0f4c0cb83af119a02544da88110e8a25e42bc862d09e6349c175827c812b23341e988f5066e25f42f485228073175c4a385d712a6175c04a820d007214b42bf92fd0b1e217c3d2880f03771d6c5e14039812a14b410680950bae4bf449b857f0b1e217c3d2803925fa215449e4039919a06ec01c48cd816202b448b41bb8756238419b827b03f607f4126824f037500e62eb8095007222fe3ad8cb680734bf41d588e107a600e4051833704f607f4434c24f0a45175e04a820d0bae3284434857f0ac614b42c784fd10be30dc3d2891117724b8c25b8ca290d3175c4ce46398ec6302a2ebc20d07a618e447a92db26f6148c382865b0e4e4ad42eb8861875a1bac3a2476b81fe30ea31cc095041a4dec96e8705271a0fd431c8763195d18e695a92dd0cf24b6c2af857f0b1e217443092870f3e265c05d81bd024a1d8c6398cb5068a4e1204ac85114d60f2c04a8a88897f0acc0df420d8ece083219bc8e104f1083e0ee827a841b4b6c0e88a6b15122144991809595322a5c45f819725ba4dec9e692df0cf2180c31585110e0202ec0638559056615e40148a9b0ec62a7c11f89490b8a025452c80b1119902562bf84350906210c3f5883d10621e943ba83bb0abe09241cf80a9012a0a640d4844b10d2083c10684bf0c720cdc3b5499d8ec6329a0a3c1470e1220a24cdc71d244d17c695985f104ed2626340898889ef15dc20484f69333061ca6c49978afe51aa4cac91304e9264e30b805e93231d8c3ad8ac8931f1d6c56b4989878e148a4c3c75b1569261611b83ec93030e9c98c827692f71d6c3b18c2a92f302ac3a949778e921d142bc945292e7132c633496f8ec61d6c6158ac9192625bc63349718ec61d6c5ca496f877617ba4b6c6e1166925ae2ec8e1292d307bc41fc83f24cd21fe12781228a2f21fc28b466d84f6255c33649038486240c11e49678482530c94c496383e609024afd4250a29056e0ad8e5a82d34ce472d8e8102d23a224aec5a727a9256e9908959242a1a6c90c49598d2a1a9c90b495784f6179413a49558a6651ca4a9c75b195125463ad8b12929323d4263805f0d061d3a4a3c75b1961250e3ad8c0c927b1d6c620493b885a108475c4939886a02fc18e49378ece1d8c3ad8cbc9267148465a492f8af22c6a496c6570cd2259426392c8925725f447a88c103bd24a69a492e0902b10342f38814924f131c3a7491987fe11ca48bc2b325bd24461e9875325ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294a136c3a10e6e1b7c3cb88a304da2a3c1de82bd10260924a7b8a7084db1b7c136824914e20f0434289ad06e109b6321856b015209b2362c58d297a2b1a2c6c58d158e1d7454e458d890208fc2c6809521bd18b62fe86c28b1b2a7411f83e107b21204558858d14c6503c47a93cd25ba29c405d86790d0602a499987e30f4a1f64a3f86330e4e2afc8df831d1505163686f823e8903389456294bd259d0d2624685830b1908fe1a4944f069208fc31694f70902040ca5593b7156a15c41d28aaf14fa047433b86dd20f9120696d83ed09561c0c1f6835b020616642b88561023a1b142408a57150202a432192fe89031b7c7de810714c229bc546824907761202383d2f50f2d1c0e9a893b68d8b040c2cc8a87152615c43ee8ac288ff4d344a643498c5a53dc11f862d0692529423f89b1156911fe11f862d069211fc36289e114711b165358a5109562a6421a8583152a12244f489390cf21b144f686c687670f3499d875507661c0c383868113261b2a23fc23f0c5a11fc1a449ef879e4cea4f2d38109a911fe3ae94a513ca529453a8abd086a4b5c2c180bf0f6a1dd4555848908fd27b632984c693cf09c412049e593c2291a1a4c62d29ee0d224f1d31d258e1b2a495c8170686232a1a4c62d047e0d2449589e1a6f64b7c285947a925724ac4d8c75d152d24ae495875d14d524ae3ae8a59125628e21a4c23f0c5a0d24a788aa114ce29d455a83b705524b749e68679017630444074349847e18b41a494f1156924ae40787a324924b5c54c4349a9e22a845338a75148e203c3d1924909aa2af211fc23f289e18b4a7b823f0692290c495951f150524ae5318ab112562b1c36f879711421ddc407492b8692290c526823e869329c411f8ab106922b1c4958a83074a53441ad8a529257298c1df88b3849212021a4d4bd047d0b461db833b057a22cc46542558ada02a416885f2847f2ac431694f7153a095411f8a63012a24aa11fca9d04aa29c454e82a912560edc11f8d130be508fe15483b70be60d2411f8a8292572a7452189b114c6095454e92db1ade25f454785790db22afc5f7892b1505272e3d289b4936329c455c89f3101d18b64d8862d15622b144e58ab913ba4fb453149dd8ada18fc054880f26c626ba4e5c62d1486272c4d883a915622b1455c84fb221a29c24e8d2dd032e365c4b2827c93633894316c9cb0206272c31689d1153e29945598575136229cc15483b709c217cc31983490e920eb454249b195661b8c1e8837d075a2aec3a98a8513621bf41a487a3249220044ee940f148927761dc8583036a295405d85a3053e2a4410582bd258527463b28a9714b218fc2b6880f01521ea441a89af153126d62b693a68c5b26d43168a54936b27744e5862d156629cc2b68a9f075e15d43a386d903b62a441a189b5148a11a41c189e10f6227424f0c3950f4a1fdc9d380a324ce09d454281e305c518b63168765152d27764e583af0dc5276e1218b9706c927668ea921108463b3a185c3af06152756955830525d10c2e334830a8593092c1e482c893a73b5475b49cf9536041c53c42a38c0a4d84151462d93960ebc3718575139e26d43b2862d1471273e3b28a6a93974b444e589cf13a6272ca2789d5139d275e33b953093ab1d642188a650c861664a1b85711b7e1b7456049d38eb22aca4e8d2d71575273e5648ab50ada513c5338947101e02a43d48835135e2af24e5c9c90eba1d6454f49c995921d9455049c38ece254a14dc29b10a908fe47a92dd26f61a0c38183cf047e21824e0c0fd01fe313a1f1c34707220f8a4dec04527c5232e1c983b711950a6e07e829a93730ef43ad8c00936f172c1b2900a9367122c3d749ada21a0fb41be83230541267633c829886370d0418d498786a2364a4b9caf1055e2b622bec2771c2a1d2a249c3bb0631104e5ef8cf480730f4468f824b0756104ca4480c90b7607746f2898a804b009401c84930af915fe1a38341186115f6a7b84fd8ece2672249c49300720094a0789ac8927124c01c857f130d124e012940f0afe00e427e84930eb64b6c3b18ce312e60ef42be44fd8afe00e427e8763164d13f601c85630afe4b6c27e8972932f1d9c65748b98ece2f02338c5792a160fd223ec63f1979094e3158253087900e601c940f0049073631486708073073401c802529ee265a0e6c03908fa07342bf88b90ec62a7a45cc02528a2264223ec57f007211f4456c7630ece2a7a23ecaad004a16042af899129de23ac456867913661e8c3d2928710be163c45c843508f926ce3b189b1901e29924d0cae70c862cea129c253054124de06480cd004d0f9e200948e807300e401285850afe2384475876307ce24b63b38b1087cf4c8c96d83e70b02157c3b39323041a26821f3c5810ec60f9a475c3d129de1a1c29187530e021a2412583af09ce20441858b1689cf0ebc1e8824b1a3e23ac2a880011bc218cc05892410e96139c0fe86e707ad23ae1e8824b125a4fe492080b103fa23aa2bfd4f7004900e6012803929ee514445541cb8916163a01cc02529ee072c01c43e790ba217c92487a525b224da0e5d451004900e60e583c325b61d4c37e8aa30afd0096012803907ce26b41e5899f03a2261a4d6c1d1038e28f2012c039297a00e401283e70796267c0e88990804b00e4a5e8024932f1d8c5224025932e) (ReplayFast.packedGroup 6 0x1ec43d287f7136a50b41714333838a1f7470589e5190d0cb613c827b03e60c761c18522858f0e1c1638a5a85972f1457d421b802253dc008817f25b6086c5cd82cb061707fc5f842cb97fe02a412382c91845086e10d82cb21f62b92165c2cb03fe2e92165c1c5048e2f7470587a3249213545eb424791ea0b2a10dd2db169e091c10d90fb03fe2bea134c62d0e9d086e15481c503fe086a123c2a9059e086c0e280a911ea091c13482c916620b2e33889490a46131c3728ce684d34f3496f83d326f602ec09286fd04d1091e87d8b04843734642f941ff91820c72008c01119be1d9465241f1815a07744588085032502362b680a927c21e9c3fc877706760af41708e1b0be50046470817f089a091c5b782cb197232b4246801118e20ebc046824b07a2086c443926b061607bc0f880a3187a346415e821d196615e43a586e502460f5c31894a10b7a51c42ab80cd27de256a046c2cb197232b42468435002231c41d78c090cf6023419c835f187a0e6c15e833321f61c145878583017e120c41e87f7053232cc2bc874b10fe07fa046ccb9195a302433d83bb011e123421a808d161e160c05f8483107a210c41887b9036e04940c985331966326c256938706e90b2e5b78cb9195a123421a801118e20cb419c835f187a0b2c19988eb18110cce15e83bb0cf643ec5878583017e120c41e88430fee1ee414c8e07036d0cb6319856d11d6023c65c8cad091a10d4604808d0cf62c3c2c180bf090620f441889af014612b407242cb8cd2195c26342998736387210ec39b05a61b8470040118ada0ebc65c83cd027600445878c09077e32b433d8583017e2e8441e88430f4a1ee43f581b7024a08745b78c09161e32b405f83bf011e0d640c680f70596028c0d4836f07360a6461e820b130d0b2e13d80db070e0934524832c843b0f341f28b6f06b20ccc198821d0595091e4708cb9177e18fc1a4940f07a22c3c1238c71077a07342b6839f195a10d42468583135e27744178839250e20043d681a901ee53bc3a986790d121a1c37e8483098e06b43388cb3237e30f41d681df10c21794181830105764982123ccb9177e18fc65681cd0ada0e7c4d788390fbe2dbc1e8808f042e54441ac823d03c6177c1378389048e0a821a4c34921f62c3a1a4cbbf197230241a48cac811b4f3496f813b0eae032c06381350119156e38183e10ab51c0e83d83df22a515f60428026889b34ec381876511d605fc43d817f03560714226408d811a009a164c81324fa0b4a0ffc3af0af900461e8824b075e004406685bb05924b040ff82210d1216f2409c1071025201e05f88068e0705fc3b28ceb17c61c0c43dd0fb166d09a61548d6304d11c0e0e28702907f023c06d474d8e9a229241bd249181d204e3708960889b2cdc67583af184e4b5c3d887a5136a1d8405180f7172211346318e0b19e215e43a487470cae19a43728123117614cc2248cf88e07203c3d1924925ae309c1e887a9106a02a4a7786870a4619c46788375199919c629984b30ce11b1657289dd165919d65eb84fb1735114e263854a889b07bc1af883e87cf0ebc1fa865708a509b61568b54847f14cc996420f99e24b8c63141cd81522efa0e0d4750ce505fe0e0826d047e07344f084ab17a6278ca7883ed067220341078a3d156a2abca2794f725b64edc39b83a30dba29745368a8b074a0efc1248a7d057a041c0bf420fa89e12aca788bd307da4b4c96d93b713120e949a886770c2e1b2c319844d041e2adc53083e71501083e36e8401041e12248ed444d957a299c5618a87091211321f3c0a9086a12244d5420f94be502c53f41cd838209b411f820f294e073427c830d8a1651ba0e6ca4d039a4fb4526830c841f513c1078ab30862299455d94ed21da10d45648ac1286e1b7456f84891019083e1078103061b4edc5e983a50eb22aac55e8ac914ce2b0c543848d128e1132107c103039b1d6455a41c1839a070413694f1095643b454d8aa107461cdc54b94f713c24b6c5358a3915120efc54a84010dba278c54c8435017e12242c18f8522b6476c33a86791b86120c8978843106e0a0c3dc87eb061a06da0e6c1c104da08fc4f094f10eba1c0a0e0c81304da08fc0e683e7153e0f4c29e86c4828b49340e081bd070605140a1820e902708fc13681cd07ce0f4c29e87650eba2b22362c75915410f9e1f386c514890f9e3ac8765152e2a842b683af0aea28e4a4f94ed0dc6121c3a48a6b101a2a6431980bf086a19ec2c18483107a14c441883e715351c0e0e28a46839b09b438181cd102609b43818759039b21ec0e68ac890f71d9455081cda81e0732381c70310261d6438148138eba2a7a381c23f0e062a5c0e28a3c86eb159421a848906e91c0e136823f1392204c5228a330c7e53b43818487075a203451b844d17a62902409c6c50eca296431f94ed0e06121c1d6880d14f211345e98a9a8e071b8c0e646c5838a2a7a0e6c575293e260c38181cd01571d543a986c501551c0e2ba949f29da0eb43a387490dd61924040874f0a060caa0e6c3790e8e1d2494a84e30dd20732362c5032a1116361d6846884db09b42c6940f14e11636240858d04da1c0c140899e84db290c2c686c5289e2ac42c6848114c60e8439b942715061b7c1368797113a228c3fc8703151e0ef419f82bd10f6204a381c3ed06aa)) (q (ReplayFast.packedGroup 6 0x31c45df8c09014e03ac0a5801107760aac1d68cad017e20ec3f08881193618442488dc10d6d045e053860b01d5029e09d940f02760f446b180cf187a050463882bd161e0ef409d80eb0296004468c8cad0b062efc1cf8117014e253c047822119660a6410e87f50146096c943883f01ca202405d84870a92120a053c0cf187a050463882bd161e0ef409d80eb0296004468c8cad0b062efc1cf89c7022e051c05d82211966041c3708299043a1fd405380a5249206dc0958129129e052c047874d1a1a3974757825d05f23a4a0a3c0cf187a050463882bd161e0ef409d80eb0296004468c8cad177e0e7c1108cb3053208743fa87fb0146220c41f8363193651a43108dfd0922389c35b4141827603ac0a58011022e051c4a7413b81d643ec0678c09161e0efc5df8249055630f41cf813b18e20af465685830cf602fc03f85492486124464d413b819e302458783bf177e0aac0758117079a050451287091966041c2b486e1195a02fc41d87e31096253c04783590662064c15d851f236e151c26740eb8276033c5df940f279a302405d8cad055619ec07583ad034231c41dd93330fc61f6410b82971949085e1cf94dc83430f2c09d40eba81e3024656867b177e0924155839f25be04949e680bb153a30f407e83cb18e20eec19e82bd266601fc3f187e50a82151c39c873b0f4a1fdc40280eb035223e41708315014e02942ea81d88277033c08b95191539045e08b80cf297a2efa08bd4bd034204ec08b814b0afe004208bc0cf153a068409d819707a60e7ca0793cd25be362c60480c7024a180465283cb1a26234c0a182b31966119c6f48dd908ae045a0d0c1a121f604ea0d0c1a1149a04ea0d0c1a102760d9496f832526f5068609d940f019e302415580cf153a30f41a5906e827704ec0678bbf28a204ec0678bbf0b6e04ec572867517a104ee0d082170276033c1858b0e8343085c09d81a1297e0d460a5846100210c2e1ae87c0842f04ec0678217161e0ea41858aef29a62b4a185c3a915f60aac569836120de387c19f8b04842f04ec0d094510296033c0088c3d042e31c43ee8cb3044314cc25985bd0a3624343808908842f033c5b7814b0022051e1ac808f042e051a0d0c13b034220b4246420fa5b2132ca4e87b10e22102a0d0c0cf0616302209dc0cf034204ec5df8ae514c60f1c9718bdd01fe083c5d883bd024e1d4c37e83450f39083e1d683d6827704ec10785b70711083e0d0813b25c6083c11085b70f820ce41cf835113ba321c48a8ce486a3320466c834f824e0d1446942218b6e05fa09dc1a1019e0884604813b08c2329209dc0cf02750886067830b161d083e0d0834f0342033c587820f195a28ac6048b6f0af623341a8844d04424efa107c0cf041d0f5e70f8b46834306842bd80cf25b60f5c2d78c3c87af15ec2d783d688171fdc47c43d7953a2c3c638833d024e03f41b283538dea26da185ca2b1959068624081a117a22b945d292930ada21543d1924925b209ae96d8bb08343120406783530616083c1e3838907ae068419e8c80834303f41cf83d719a632042c183bd057a4b643d887a50fee09ac45381a087af15b44ee8c87077a049ca7a85ee87131b14592435398a2277462c430b819e083c1d48e1f170227745c3420f994a04ee4ee8cac819f04ec3b280cf19be4b6c647820f19d60f442c1830b158a071423087550ea6318c34384c70fba19c4678430b87a2072423087531092318a107d40f166d051ea88823d0bbe0f5c1c4891f09d904ee3b2813b191e2f8c613830b076e0e4c1a18147158a073c46588190f4a09ac25b820e828f1d945f18c270276323c43d8343038a102a09dc76506a62cdc6138be302762b140e7834d119620643d284b7028e33c21a9c76517c6309c1a98ac503920d34205cd0f11950d4e3b28be3184e09241858393019e337c2bd81c508160eb440d835319e215a42f987a30fae069407b93d90e92078c2f545f38eca07146848c2688171d94613830b17c607141db839318c627ec3b28c27038a343a08bc57b0dda045c205936a8aff0eb414b426b81fa0af413543e398a215fc64080fd07c60af42f9462d969e0f54a8c8c1b18a215fc64088cb057a03f42f9c26b103108861d683d10dd608822f5c6331be50f5e333844d299a20741ac83d70bd511d62398475081610e4013446188c21954333890d098e1b9c2a544618af64efc48f84610dd61a2428d45bd8dd2230a2abcc591c1633921e7ca8f14e20b44541426b8fee1e940d281a105c20b942a0826704ba09aa110c6e7079e0f5c95f8a2f0442077a1e7c57b094228bc1e7448d96aa28ac5c3444d8caa199c1e7408d839e0e4c07e808c87cb125c4ff40cfa5b61d9464783b517c60e4c1f28b3707aa10fc008814b1a26073c40785f30f460c2c4008c2726f6033c37e81bd024a33ec63192e311a633c21f2c3d5087e004496d81c90eca2f8c6478ceb0b0637ec2ce436f89421d4a185c2ad05522f8a171c01104360b8c185832d875e198c47a897d065a09a60ef868304d10cb60e28c5909aa1ec43d289b501460cb45b04349909e48d2171c2cf0436004496d8d1905c60c766b78579059e25f427983af0cc602545828b310592028c13c827b0bd20c72171c97d0db235bc2bc8663038a0b8c199cc230fba2ffa171c1c507220ccc6458ce509aa) (q (ReplayFast.packedGroup 6 0xcce199948d06a207fc198433386a60ccc3ad876317ea2fcca0a802486a70ccc3b38be8866706dc19983530eb652f453a435386a6483401281d1282a26a42b1875b0a5a30046108127077a26fc2478c1686a725ec2db802486670ccc1a8c7670c710cce0128df706631d9c4a1432d8eb62fd2193c2ab107506de87d81b6864b1d6c5b24139a5be4f340638139011204d41e98d8b05c312a423380e4836f009417081b7064a16dc18e4325836e243c4cf41b785c21d9c171802505c21d9c0db893c863b1d6c3b18c6686171f542d242e38ec630fa170d0fb2a3e0094171858505c10b8e1e98d8b25be050c23393cd018e12fc254937b0e0a1c040f0847300860392170c57f11c1096e3ad8b8a836f4dec2bd84a9124a096c33086d1036e1bda168c08b01c9095612a811104aa04f4044818e8597198c051821b0e890b264d2880e835f049c2c381af05120a1440142c5895202d4332894113190a8e022803f01b50a660e186448137065c1e992dd26f64f3404d92de852f0af41dd91b727bd09f61df947884db1a1496483d107da4edc1be94890f060a820b6c76f2656178436140f184d605b204dc09b01e109ae135893b13b109ae20d842708523af2134d0bb1d1a059c7dc415d9f6a3e6c0ae8e5a82db3aec7664129809a104204ace9902da443a046d23b1a0e1be2008c00d16ed000e0018403011a000c4e88011289e000a008c08d0022139c00140118022052c96d809511120da486f808d03fe04a483741df870621a204ac003011a077c33180951c462c3a0efcd9703de0ebc3a487450b16171c2a886e71a4e1d543a981178c06017a04ac0110296000c04690df25c6365c32b80950dce077c2918cf9070610645a99267000602340f780110296090406980d9102a14e408b4095800602340f792db0022052c1d786570cd202541348929098e152c181881107020b141938d751afe0902134d017000619a432b80110296131c01687110a72404204ac0030cc64b6c0088127012904a65b7826d1721029e2a8836f2a4d02565ff80a716090236001944f011a23ac001408da5b602346048ca50022000c638856d02960d9404a827d2a31025661e80fd07360af419e814b075e06943ee87a30f4e32cc3fc857911f21b64259874b0cae19a426380951052049427a851f0535025658781271b4a0a3a046d2db011a04a4628809517e104ae2eb8558812b000c04a832d15f504a60088bf11866318c0e78341055a052c1b2906e814f323c64084fb190d0236008834725b6052c0018365014e35bc2bc811d01fa3f3c1f0808c814f000c053827d1c4502360468010814f4b6c008814b06ca0d1c00183af039202342bc874907ce33e43828b5311ca00b2046c14b023a04ac36a8fac8023029c96d808d0022000c33183af12fa35bc2bc944f03fe086c0518c71196634640948c3c843709e413d85e907062f62008d4bd002102360538003011a086a12ad23526b622d210dc00308064b6c1ea8011000625f46b786d90af253dc10d81c505c6320466c8bef03fe314210dc00312fa23d4331831d04d22bea053c403000502361ea80950021000e00181ff014d000ea5e808d21f6000c046814b0436029c2548ba5177e05ec492825b0db22f745f7826a84372efc10d8bd08007000c12a808c84bb12a412dc66111ea34e439383790d061d442fe86c084ab091c053413ba7ba04ea110c2a3255504ee05c82591a61000ea5e800282530af410e4003814e4b6c001812929ee2fc2094cd19011a04a487d8afa825330f40e281291195000e04690fb014e000c09d94f7181104ee00192db014e04eca7b8aee8277029c0e294f70665000e1cc92db1a32029c124800319662c3c63886e10ad2041c1de82bd05ca08743fa87fd014607344048841194a151c269866109522462001c8f51a3204ec5828b3105921f7405180a90006198425489251a72514c1bc81408277071409d42178af619842548d3906f2148c0dbc4d70d9506862928c9a828f23fc233414188e6067c3a9413b9196205c40c92490f4a155c70584d516610236a5e92db014e023409d81a106ca298c5d280fd177e073c1a38bb115ca049c1a9413b811a298c5d28bbf039e4b6c5d887dd17b9023696d80a7011a30f45418c33028231740a381ab039e30cc1da8393059604ec5f886330cc20aa427083e2828f30f45418c33028231740e7839329ee0fd45f886330cc20aa4270862c8283073c1a0839311a612dc09387a510320b2c4658bf0811b023405381a102824b6c1b28a9d01fa31c419e811d028e32ca0a0c08d25b6029c0a081b71a260d940d0811d039e0af41da839902fe2afc33082990592041c7ef87f51ae6389a0dbc1cf151d050604692db014e0d940a081a191ea4dec1fa865b098d05060a08347023a03f46b981a105a22f143ee8c22834303f408e8c8b028f14a429c8fda82832a3c0bf86610fba2afc09dc8f526f64b743018726811b437c96d8d1306ca37e405394f7011904ae08e80fd1f59023605392db21be344c1b28da502562ff407e808d1f5a19841fa811c811b04ec04682d1183504ee5ff8c8104920aa412a412ba9ee0f3a094c81724924b5c62c4117998e4192067c46708e9029e05380cf297a32e2075cb61057a2da2053d4bd022e029c1a880ea822f03ac87d80cf181234840678b0f022e) (ReplayFast.packedGroup 6 0x85e0108d4c83a700843ae8b3883a300843ae8b0e839732f45e1863f1951071e3909228837706ec3ae83fc83772e543b28b72836f00844a541b597be18f431d8bce834b049414b417b8eb22c420a0c63d0c762ee2059c765167502be0108cac81370d9c1f6402586760e446f340218136008401280af063a02cc41686010b6e151a057c09b297a026c05783c7105a009496d8991087221943a982bd067a1e8c37e880113d622aca0792df12f604942494025813602cc41692d3004a262425481398c2e0f5a059c09b078e4a2404d8021015e0c92010caa3004102be05783ed013502be05794bd013502be4b882cf015e4b6c1b340af813652f404d865929c653dc96993b713121a0c1bd85ab027212a40f086cb0bba11cc05180af016622c42f585630ef21e8c92481410176263c12d8581036a4b5c4dc414187c62664071413981364b4c33c94f70cb2513c2b185eb131e04e412d814102f6232425a417b8a562dd20a0c5810b1e217492492d716a20b2459e41398eb6123a04dc7670b0a026c470814102720b8c23080208273050404d858511c213f401290fb07ce04e42c087630c16008427392e3132e22e449982c88283026c96d817b036e0f9c2c08141115a1d8c296896f144505060a0817b01364b6c2c288e10ec6288c3ee857f09660fd433885330caa06943458514836f161404d88e1028215ec16792db032e4dec1e990fb115a0d942e581a507ea047495a80fd1fb602ac2858a28834b199c32a84c682f7026c3b181d121f612020a0c09b25b61614470802521f604e43b18a230fba15fc2bc84b30ce214cc1f987470dca11242284139838e0f9a04dc767013604e40bd88f529ee07fc0db832d18722bd417592d70f621e940d284a904ba34e449284030cc20de4a298b9d0ac623440a041a583fe30dc012855f048e148209cc09b027223d410b92db29ee009487d8247059e0bac0dd839b0a2e06943d19249039631b43ee8caa83974e5c96b88fd039630120d2d397034a069c1d782ca83772c043ee8b0c82730b3c04d94f725b60cc419b82bd0776074c2b1839b0272172c23a8e0310ca078c3d28777131a217c0dd824906ee1cdc2a183888273158c0e994f70662026c09c8353059e244496b87b10f4a382ca0188bf01ee12cc29984f727964cac484874e83a753dc198809b004a270c87d83530736244497e848b119224e496b86790e0a1c043d887550f4a13d41bc8383034e0b54923409b813605eca7b81ff03a505ee2d294f70041026e0bd84a9013623d469c89250cc20de443c852281370b3c0bd82c50762026c318417b804a0b3c2c290fb25b618e41238ad1038e2c0458682bd067e0874054821b02f518e687d8631838e0d4a316d0e10efe4572305c767187d0b262b182c88c031d8c54241d183a239fa28bc85f0a2e1e9461c8e0b195517ce40392a304f917ae0e3898e8b7b273c2d7c0fd0ed5074e0db81d28b4b1d9c49e458ba6c60dd228bc85d10be49243d292d70a2d161e03680da8abf157c4d9457f8ec632d22bec8970f2d0b1625480b50cca2634162864f01c91256065937700c6038a247c4951982123c66b4577a9de1a1c29145218a4230ea241c0930e99086e0e383af0cc623d44be89770e4e120c10d80a3043912060e38480858f356c06d41fb83f60b1a067c577019d0f962b283e482bb05640ae455d8b0627a2135c51f04d5114e2d584528aaf245c663440b8162102a053c37f014d152e1968bf080430b3c010454782960092224c4490e9112ee0cc84ba86570cac3a7454181ae356a28dc1ad205111f6321847c89db2c4c2768cbc8a2f0cb47058c0689eb06ec3d2880f12a513b66588a2b181913861998972834b06945de8e0b1739069640781a51946041c61b41d383a6071c57a44d3a35a098c8a744cf886a26aa25ac75b16b112c629984b3069112361dd93328907074c586448183a62c42176c43d1a2d0b1e17a82ec84a30f4468f83ab016a09446f088ee84a30eac12580b504a2102c13d8957058e009a23ac76710a110e63b18a0e84a309440648439015e0282163c0cd058d119e233847288df15dca17943908de12d40f04457a7a6274c76a953e889b1534a48439f8d4e2d220adc15102b506961cf8563034910666ab84190d2a1a6c9114419a4561a9c912440b84960eac6f24389871224421f3c76312590f8e07180e1010a119a1ebc65d0d950f3e044857c8043509c0104393912e227c40487db0576347413740218ece00821b7d28b0a2d00861c9836f004a008419683cf07c624bc0e383d70f621e9440781bb1222122c46489390cf21c14380875505aa0e041c188f10d86490430f89051af10f5e49783d687c7071c9cb83cf03fe24442c0848b25ae492442e92bb0b1d0f5e96b8910879f07fc4e14393804206dc0ff835286df0dbc010832d038e1d9c6fb89110b024b5c924885d1bee158c3ad83898712163c2478c9e871314ac64f436f804206dc6fb83538ece2542106c0e128c60392010c32d036e1d8c49687670b0a23849718cb50aba14840e380210b02265c10687ae8043161447092e3196a071c1d6857b08064b3432a899711720a9c96b8cf90f622d4c30387a5096e2a7c0108b7086a302d413c42c18db612c437f82c10d9d0cce19982ad05522b9a199cb1105562b72196c333065a0ccc3b394bd17d1)))) (q (q (ReplayFast.packedGroup 6 0x108c8ac47db9d4645ac216916c811b1f6c04687650f16520a3edc003299d02363ed8611078a1f5c9228a4d294e503c34692d309f22f4c046851311261ac48b947db878a1f5c9228791018e2934a53940f0d1a1964009808b25a613e44ef89c517a6023430185130a1616a408e840d0c32115c115889320091f668ca86ad2441026e3cc809a8faf43ec1e5931f26a20fb23ead31d120d014606a80d700a2261488c47c1839e0e5450147b98eb206ca3d7c5750156527a3cecec723f610b4211920110e6472a3c1c4ab17810c2609381c9004a0c2440b854325f51e060da8be08ef30b4c23c416f81523ce20b2c5b502ca05bc736416582ca3e747cd476f928a2b8431e8b288ed726845934767894a1b2a3b1d2eb1aca34140a78d868e9b3f5483d815f1d551b1600180bf0d360fb43a686c50eb720b4249474d817e160c0e182990f46492496c874d06aa124a3a8c3f30be602fc2a5474d8c0202fc33846c58d6e02fc36243f588720fd419e83f28e97052c36dd2db0db5119e0f084668e77145c3ae84f48e7317742f186ca8e571d742d5404f87560e344c5804f01620d4238fc8570f0208a238ec3e7038a1692381c0b1261d1bfe24086fb8eba0ca2359d2e7269d05a60b4895b0d421acc919447383ba009c13c846300a10d461bd8d7a816b02d4239827f06a11be696b84508447021404782228b171d742b3c40325ae02ba00dc565003503ae0758afd0b16319c2ae8a4d187d15762ae8567150a162c63386f58aea51b22b3c6f518be03ac57e8529069a073c1ca856729651bd62ae86f5138a314a37ac0eb15fa1574a078bf3076e1bd4542858b18ce0d341e9853d174e073c49146ed886216622c5c55d0dda03ac57e875d187e529c2c58a8501fe12f408e873d0cee14a436e889120011bd69f8855c8b171bd42c540eb81d6070c54281c5187e1bd64168b628ddb2f4c62f458b8eba30fa075c0eb187e162c5d3855d17a61d741928c668b1715745e989c518be314c62d80a9101e162c62540eba89e157421881030b32271463385710ce623144eb8c5e8043008407540038042000a0bfc02102fd073601081cc8947008425146eb80425462374c0211c611b9e0108f048dcb008468c46db8042344a36ac02117f91b3e0108d3a8d8b008452146c380422e6a360c02115dd1ade0108a708d370084614468b804233da33ac02119c119c60108bfe8ccf0084619466380423202330c02118f519760108c708cb70084648465580422cc2327c021157d18e60108cb28c63008467941d580420752305c021164918060108b048be7008457d45eb80422c3a2dbc021166d16ae0108a9c8b4b008465d458f804232922c2c021193516060108cb88aff00845d2457b804231422bcc0211505158e0108c5c8abf008461e455d8042318a2a3c02118c915160108ac48a5b0084563452b80422a9a290c0211761145e0108be48a2b008457244fd80422f5a27bc02117a113d60108bbe89db00845f144b58042294a24fc02116c1124e0108b54891f00845a3448d80422b4a245c02116d112060108b9288f300845c6447580422e02238c021172111960108b7a88c3008424f4451804233b2224c02119d510e60108c86886700845c344158042309a201c02118110ffe0108cde87fb008464743f580422ae21f9c02118b10f9e0108b3887cb008466743d7804231221d8c02118250dd60108bc885a3073c0d941cb8496418493541b3804232ec0e58535154214c465b851f05a22784a7b8b1325b630341df80ff038631d40d9858319610b46010837519760b44606940f1626072c29a8aa10a6232dc28f92db196231d42c183bd01fe06ca1bac02119760b44606940f1626072c29a81c315410b4616880211976072c29a8aa103860fec58942d1804232c41d888351976072c2988cb7193e0f5c5e182d1014602d41ba8ca887af32f4658867b07621f9c14084ed05560f2c9e68c7501761232168c02119620ec441a8cbd1976072c2988cb7193e0b442538ca925b610d41f28c750c661f741f342d1997a327c65884910c220f5c58993cd07a642c406384bf05a218821ebc0211976072c2988cb70ad214d455080ff0cf6327c248851f25ae13ec2ae87b1195210cc2a2884b0ae6355423843b1996200843da8cbb039614d455083b1162609f409392db18e90ec61fd81cb804232ec64f83d7196e165c1d8852503950ec664f83d7196e14940108cbb0b36165c1d88c9e87cf31046a38b7287af00845e98cba8677160c2f941cb804232ec2b98571082a0ffc654840f287e4b1c98e804304f22f0c0e580a909563cd4724842b0675072e0108cbb0ae632a45e181cb01523cda1d8c021197612ac65e8571196e15cc654840122ba1ac4355869f23ba477c8f083898bb249a21a9d40f13bd0cee8e9943f1e5d0cde1ca901d13750cc61bc93ea865b1bec13182651e010ca60108b6e864b00841d780030dc60ebc2ba87490e8e195ca2980f9063b4e343a742eb83ba0392171c1c516650b2e010949f00050b261648af90dba2bfa164c6df12d90b1674790c3217a11e4835426b84d6266c38e91b90e3e48da135c6d910b21c74914872b23750976283874e834300840d08cb284b71194a1f40f181e209ac12d89d9083e477212dc42b2751091e2b28dd0843b0084194405f9216017a10dc61116e1) (ReplayFast.packedGroup 6 0x16dc09383bd038211242c183fe836b086c0da93ed09d906d610d818507fa061c2a281c1067a4dec37e87fb036a503c39b8297082907060759427043506d60c38545030a0ff40928127294e16da0c3c003030e23841b08470830f0fb410d418590061604001868b06aa0fb2099c819084e206c7614113811604ca086c0070fb21a543499180812b221c1e1947507da0fac1be805106c2271404a8185021a044c49b8ddb27ba0b1a0c2d47507864a241f683eb00a2271404a818928f619cc1b086210f3208040c3837d281e221c3b692af05ba128c453880d126a2e7c5e387dd175902561f683c307d601444e2837d06c21e64a3a9289281e221c14080951bba06140c080cd28f6128c3108673036a229c40693f10cee34a42cb854d042650a416241b59bba166c06a80cd094651eca07877f0ce606d44068935168106d6339886b0f3902561f683c307d601441be8361110e02542a080c98a6a063a04ad4e700a3271444383c301360fac1be83ed0192014411780d7053d01461e183eb06fa221c04d94570192128ca3a9289095619cc2188829054a0dfc3cc83ed281e0f54028934902922f4c00e86770172036c04a88a7111102565e9867302fe0a0411b823104a6210c0da88e90fc21aac794809504c20ac44288fea836b19cc0bf880d045609a426281b480a351d41e19289019212ac339817f110e026c15283eb06fa0fb40a98591038208c402882a1053e24dc31588fe83830f0c1f5837d110e026ca2b84a310520a94a0781c1114e2032251d2a92555070621881670d460702028c829110e0f0c04d82a507d60df43cc83ed28ea08c4028829e819305fc41483c307d6221c04d9457054a0df43cc83ed28ea4a24a07884b0192224407280b900524d2402388ab04624ab415093b321da128c71a88ad029a057c4288e7d1ce2098c73748ad9c6a059c45686a911731aac8b448ada9ee2162251c80d04563ecc7d586b5094522ae072884b019202e4023940f13464d841fb880d17a619dc1158d2891230f0c1f683eb06fa221c04d884b054a022c49b83c307d6166c1bd889129b1214607e81c315b5212e14f822f01c520a64e2882917a6103a414cbd3110e0f0c04d808b00920394152940f2692129c0bf9475251212ac339843101b61e643bf92c71346370c9b0885108620704414814d02aa212a428c851115605540a78fb09157403c0af8f9e905310c40e088290d3e412a453d401114e10c41fb48a78d6222963559200854b0f0c443809b07861e6408e857107d60dfc1be83ed29de16644e284db0c560a7c152822f1a22036a451c1c30591128e0b38e351f66128c7d748898456203469448878e1213e2441c1551ccd136e08e84db2789220636f86e119e9070683c81c10d56430243fd18b0d2646320e0c3c32512129c25581c090f715d4001435586aa1d6423848798e1a00b2196c32d1bbd21ce0e185f290d721ac4398b4b170921ce31e863b168521ae18691e916910f261e4948090d30c9c1f3486590ba21aa430c5f71ec5217e8a7907502c23f420dac1b519952176433804d2839216607e80ea90a31a8c34b8eda909f31f464e8cc9076a0cda425ce690d2e3992424c6151325210e2c89368907f073c19b483d87ae1b7c1f2483b8a72155c8da456381fe158a414cfd302be3aa240ecb8922062b52213c8191036109c762481b885610a48fc48199d8247b421691ee8cf705740e181cf1a6619ec57548158386073c5844813901a02340e78c9c900f40ac0a68fdc8ec70d3446f42c386060b0c1b4445b86d2116c1b546d5811a2aa21fbc6d511b22b341fb4167a02a059c74644438a121d8a0b3c14f1f7105760e781c3162105668cd91ad08863c820a9c15902ba054c0a781672021054e74481531cd905be253816e8e071d6418646d591b2472420f8ec48d9f1d94403466d8daa100c1df85ea8677327464a8c03192e0cec58344c1817e516413e412b871604aa21dc54f0b31086e00188e08143093405680a1087619b20b7c6cf08620c340e1817f0d9e06ac40686f502de071429a8bd328da205465a854f080213041af86210a4a086c8ee44c1a6b60f3c3818193116207c4126926716e10f3e042808901b2035c46a83ce82df204c186816f038a11f20b7c673038605fc3678813090e0c340b7855b195e06cc2b783a3015210d42c1873715be113ca1588390f5a06a426093f1196905be0b78813838a2f020b7c35f0c4219cc0d5880d061a07140d9821b02de0c346578435090e028c56f86d90dba28c465a46cf838605fc001948d0d9e16021ffc0fd0386506a186c813194e0ffc27c8819061a529a40cc3ff1026329c27c86fd0206338c40c817f164e070c40d80eb0c8a1e8c40089eb25b6320a40dc81902fe0ffc4098ca7164e070c0818ce3074610c42cc920d0ae2320c1a78cda90270ffc409881b0a62336a40dc81902fe0e540e783ff0eba338c3c592db164e0d3c641481390260ffa40cc8191706329a40cc3ff0a6a204e3ae949f19c5192e1ca864a849f0e0c125824f11f61d4a403c75d1675200e00186ce8ff7000c34547eb8aea27da3f2c0c727991f8e06b93cc864f000c87d868d0fc61d64228852d0cb623849bd86fd07a6000ca0793ed279a4b7c34d8517017604941dd83270fca201467d8481248a151a3f1c003121e23823f0cea322d6)) (q (ReplayFast.packedGroup 6 0x1ae496b945d04f61ec466080a313950c3e32986810d8d0b3630b84c6858f0b14a7682a0858b048c15282a1090e12ac2538c15061a330c1548bcb058a14f42ba83af07a61d2458e86690cae131c49c42c5854212aca704123a9ee53cc18782cd07a20a84a7b82c707720b14253831501520c3466082af0aea16346218123197e15a4399946d02fd048e1e882a10eaa1a1c3a98603059a0b1412b87270246350c433431585420b34253830f07a253dc16383b9058a0a9418a856d0ad20c346608cbf055e16349f88c430c9605fa18ac765058e160c15282c527c21e8c924893f01761ea441a82a1059a129c187848707a253dc668830d0aea1b8c2c68435089e1d543a9837d0aba18cc30186870e861c9c5be86d91992168c5f78250861f0b3424382a129ee0b14152875f0ade129c1868cc30c86203c05493b8859b1d7416642dd8e120942166c765054253dca768cd0858f503ca7b8852858b0b1415094f707a214f43b294e0858b53dc3b28bca856f19943b342a5854a0a840e7880d02fe532436a42a5a1f62032150c0030541071e15287230e1a071a152c2a5246e1c5c91342a58e2a1cb491842a18eba0f9214bcc1725ae3312147cc17012a327a0b2ceed2889054e0a9817e82b716d40b2815702b509a61348579020e193a134c0fd0ac5094e13f93e684a3094c63f82510eba31a2129c66104a6203404694f118f9094e1298c7d011a2c0c3308c79138a31dc27d8bf90dc60ebc4ee8bac84a753c433042518cc209440818c7e84a3198404a8bf904a631dc128880d16060efc1e3944f0f322eb44598c2e84a3198412883ed0d1a51bc255825318ee0f142cc93ed1a5e1e642b88bad28ca08ac431425198fa02344068661012a2fe41298c77011a0942129c9c50cc102ae1e294c9032e15cc6b080aa84a32c0c27d8c78843b1044a6d840e843708ac6ca8c4c83fb1abc8c5419fa4a6179c0cf84dd086e10420d3c0030dfd05d6060875d08050306060875b0d6d030616792db018219c436f839d0ade23e407e81770ffa1fdc3fc81c30eee1e84447889d289e1b040d487410d864dec96f826504ce0ec437e81250a1614bc0ba8735084a18b2059d2d70871028632f81fd0dde4c9a027c88101d500e6059840b07a2347c49b824b053e139c12883ab007202840278219171602cc0d3809500721d64105c75d195d02ce20583d11a3e24dc125829f09ce09441d580390142013c0398da7251e072c051820b043610d4059821d0c6609dc0fe8da912c908762b7849d0f5220d4691844e816702cc20583d11a3e24dc125829f09ce09441d580390142013c03781bd00e6369c10c928f038605fc40685f1043a4c1422b861d04ed087629a81a68437094401c87030417102c1e88d1f126e092c14f84e704a20eac01c80a1009e08645c280b309ce069c04a81b3038a160c1e8824b0816347c49b829f04a20eac01c80a1009e01bc03983c9251e072c051856d136a1e8c3d49249106a082c649859d02fe14d4109cd3528d9082e27383d10496102c68f8937053e09441d580390142013c10c928f0396028c34489af0c6609dc0fe861b11ba2592059c1a7012a102c1e88d1f126e092c14f84e704a20eac01c80a1009e01bc0de820b016606ca105c039034e025412883ab09ce0f442058d1f126e092c14f80a1009e01bc0de82018eb21b3c58841a788160f4468f893704960a7c2738251075600e4050804f00de06f41e4928f0396028c105818511c252fc988817f0672069c3ac8450834f069c3ac83e6834f160c0d387590cb5069e0e183bd024e4b643d887b30f4a201424e83150cea0db42b681a6809f16ec02741f9839a163a0e0c397074213d20b9c39b072a157a060c671067e152a012c003038205cc2968185004a53dc2d281f907ce1c741ca869b0cb60ed4240808f018202ec035851704920aa441b892a80d70d7c97288f300d64e2a060c65b0d3612041af808f08a2135405f87b70182145c972928b06863dfa060c2a91aa203020fcd3cd0eae031c45782cd0901009600181c10b4a196c0b9852d030a151c10e94f70d3643ec15e85a5076a0f9c38e8f790c62114426a80250f66201418a8317024a383a012c2bd07220ed426a80bf0b061ec43da92490eea205c012828305161da42a484848383000c0b9852d07da0d842404173800605ca0dac09f0719061e159851c82e705cc1f380cb030e050c96f40cb8196352a0c3c17307ce22dc0b983e7030a503c96e937b0d02131c240808b0c2e07e44b341779c8a23e20b9c18502e6070c001865b284e000c2a381ab08a2160c96c84cb0f621ed437e87a50eea0dc424d88550d8a19e429f848482e706140c394f7000606cc1ca80030366072432d83410d36070440b88cb024e0ed40da837305761be4240873b0f6a1ecc0f783ab0fce20140b986fd061e11443a780bf133905ce446879b0682000c18d820b07ca14bc0b9817701ee01dc18182410db252520e0c1c90006492437c41b580061a6c32d81b3036a049c0e48341076a06bc1478817056d06d6001869b0cb6049c0d981c906820ed42a192d90f6649243cf8805102e0c5418c88cb0416120437e87170e7607bc3a7875302ee171c03b891a830f000c0d981c90cb60d041da814b030a151c15e839106ca53dc34d83091b4a06ba0c2c7fb030a0ff40c38545036a) (q (ReplayFast.packedGroup 6 0x129c43d83af10de14d429887470bae1bdc6af9267012100fe00182cb0a6a0ebc43d834900060b2c3a380f301b2129c0a884eb1bde00fa0a8c003059614c41d7887b000652941a484a701e6036416587470e92195c184817f049e513c046832503b605441a0833912d2184418b415182fe093419b8fb702a2404a0edc0030692129c43d83af0e92195c25d80f3049e076c6bf424d897605fc13a8373049a0dd41fc90a48683129c25d80d906820dcc126837502560fe4281871500590dd60458087004d0d064b483f921090c9600194a506490cde0b081571f4509d64039084849f0d243f180f2807f00fc1a0809082c706540b1817e81e703cc0018349094e21ec1d782cb0a6a14c43a4874702fe18cc32b800109760bd4421815b0f92046c058833704ea0e0c0df40f390f60ebc127874681df03bc0798152866f012c19b82a282a7063c0a9424f8596000c1a484a710f60ebc3a486330cae000417a824f0ab10bd622f809d887a027406d424f80065294127887b075e1d243198001289e1364369832510220bd429a845b0a06530c3a7437381b20fbc13a4371801e005c048436d8c2202321aac1dd13290d26a7680028687514c95543098c420c24045808704ea12ec4894341823a4ec40959266867f1ad434e9154867b1ab435091bc8677166c001422b8456023200ec01d002e034219bc0b1256e0042078c0f101190c6e24b808c86330c6435886af229d0c668d586b522a10c5e1a68b70862b1114695430984721882166c68d00060b3447042e5a802023216ec5e325f10b363ac82cd00061202166c0030eb220b4296832700061d641f394270386151c07e84510b06221c107865a858b0ef409383fe856f11843e28856854b123c23a886309010306060869a852f03f407f8ba283cf079c1478f0304c63ca2147c26104ca43f2134c5570a7219dc08e86e704d24002128c763149d08ae8ce88c7232d04ce099808c8437056478d84411e3906961fb808c8347115c046416588020232091c52f011b048c046858502ca068c87684ab2909068e04681231932068c0b28c9f0746161496d8251034a2a541a7948513c22c1a0d2c08d024605942c285352915068e091808d0b0a20340d185970a9a0d244f088131529068e1fd880c82cb048c04685850aea059440683fb0b2d0596091808d0b0a059429881a482cb048c0468c9902ca068c61a4165834a048c04681650b0a16341e883cd07a60944583853503fe2a54093833a834b048c046949f0b09068e3ee92db04a10596091808d054902ae942811c811b02ac046880d078a1e641eb83ed06724fb41ba800307ca1cdc9bd890f281e4b7c37e8251034a0ec2055c08d052e2032046c2c5015615c40d1808d0b3102ae1158165051e174c0d180ab197e203c9f68bc68157068c162821b074a02aa147c21b074a0b140d182b702fe02ae05594a28457068c5268165056e2aac66584b727da2f3210dc1a3149a0adc33b822b023a0b320d1c1a305ba059410d864510aa15b46608e0b1996216c162421ba84e0a3c0b282c5056e086c2b8809517d631144e286ed09f6310a16ec2b702fe2714162428f82ca0b1415b8a3b03462c7c2e98bd31631068e08182c482cb0b1408182dd0f46492416281650ae2068c3ac86ec83472c7c66282c502464b5c147416585ba068c0b287a70f3e0f1c1728c4d19960e94906852907d2094419c830885cb0b9444282c486132c7c665812727090b960d182c50b364b6c12884f90a16141c16e81650c26509c57b42dd858a0a5ea5384f90a16166c046c08d0861068e16282b702fe2aaca64875915510596162816507361e9c3fc82b70346094415e833f0fba0b7414b88f905ca2aa455280f70eb214c487684b3251a19fc5554297858a1f7414b42dd84a20adc0bf88f9052f1b6436f944517a6332a0d1c2c502ca0b3c15b81a3045604744e2817f06963eb48a48fb70e2a1c840168fbd0e1613cc33b83a90aea03e20d1cbd3058905961628bd3059e0adc08e822b02ca1cf433b86df1f7905960b282cf056e0a5c115811d034619dc166c8931f790a5e0b283c125120b142b887a70f3e1e8c92482b7155603f41a58297294e36ec2cb4297963e53dc14b4165859a094415e839b059e1e9c3fc82c5056e0cfc3ee82dd0456059466542dd84a20b1416787a70ff20adc2b882dd02fe23e436c941d10ba219408c85a909750b7625290ec859b094416287a70ff20adc36f88f9058f27140bf42c5858a0f5c15b852b00060f9432287a70ff24b6c128883d11f10b169d78464856f0fb41b0835d16ba0fb41ab825106c20adc5e98b790fba196440642b7905a1192152c9c50b090a8635586a320f1048e3b282c5054253b415082c50aea12ac091946d1551048e150812309564b6c1288343056e0a941ea884e82470b1415b8123054a0a849f892e3058e121c25584a7182a2aa43c5855d163a0c34661830905ba24e2163c2a129da0b16162875d054215c4a7542c5856e0a9415082c50eba334466582c729d22aaa163c34d066d0b1609183b70772495c1e58aec856f0b1416394e102460adc3ae8c16856f0a84154875d179a2dfc18782cd056e1b2c660865f198a131c15082a526f61d4c58f838325ae1ec43d28761136a028c9338c4d29d24bba166c30f054a0b349bd87530e9e331458f83790706) (ReplayFast.packedGroup 6 0xc560e281da843716f408e88e71fc505660ac8315043510262d48409087905060d9814108522f020b3c1670856057c0a68e7c8857220c7d244298c7a11f4186429385263a1a213c0fd01fe3182175ce8b05d63a22212c1650847070c0814421a87e235c072441fa14242941dc9092883b18e40b2858e86670ccc34d41d3838a074a0fbc61703ed106e1eb9200842715ac0578435042507862b6880f26c6084a059c0b30ce1033e127841b019e1d742d5951f04d1033e20d872b02fe12a4a5392d3092a050c9bd8683019e1c040f0441b82fe27142964415858e0612205d1730e7e45ba202d16d22b20f5c8b543f586f24e92092c1250b1d017e16a805e835f1cdc21c83f307ea0af41ce81ae85d70f5c74142d383020fb215bcee31dca0f5c7734135a5ce09aa04cc09902690a4e85883e5212907a60f48e84842b27bc340864c818303042a541e9a14a0f9484941bf85a649f450e419f8956188209ac459087903a60748195066e3a82074cea507ce456a06fc0df01d208ec1188135033e3a8c2e1812300b600bc1f3911f22de456402c85d12866079c79f92f0833f45a40ca8ea281d3048c31080e9030205fc254813526fe17f469f85db08de17242ab40e981d24d3c2fe81358e2e45d2074c0e90bba4dfc8b9871122e9037e2ff80df272a4d3c9e380e9833e0f9c391916481bf17fc02d823b046203a474e80df1d420cdc75287951ca204d430c85db033f1c8c7574135847608c474e868d0d7e1af47558ead0bee017414986250f9e21f433e40df9a1617fc06f87230e2e3abc0cf8eb081bf04d42ff830501bd04d69dd94330f2a4de435f8e471ca23ab475581e924a20172074c23107ce065402d802f0246075c3918717026a0164074915b22ca459c3ca85db24ea3dc435e821522c503a602c805b005e17fc0eb81bf230245fc6f58513286240947e880e9033e0c1478a84831ee9067e024819e837f016402d802f28661e549bc81bf1dc23c5c10ad10900b906fe9dd86bf26f21e542ff805b037e3df46a78f7b080a067a0dfc9cd0efa1dec958924f03d201748c84135a246447489291212862144ca1987951f92407c7858f6b01d2015c241405b80b6438409a8e93076e06541f3812321c6001486e90db28661e549bc93951dfe3d8487289cd0e621dec86c924f046201748674135826a437205dc043017504d69e3805b21c217fc30490e30e3643a205dc4110b4e4f1a02dd0dd0a0e43a402d871521c5016e86e93c90f2a3d8409a80050a12406c74980bb078610fc86d910b27763f04346805b056e11ec87240bb8176001474983c321b620849c7405b8a0e137c7b08135000a142480d85ff21d24d8486785f9062606fc02d934f0e1a439a02dc5092036016c10a87d326a608ec74983c310ae436c8858fc0837f43a438c90d8826b04d435e825c826b17fc284901b267a436c2839361278e43a48678e930062226c829412587fe1d74092803f0ce904963b2830d294a1d7420583d3095652ac0df859b019615c40928cdd0f8205fc09a818305d5102e3ae8765061a529459481c50eba1d9418694a5165253dc60f84ab19ae4b5c3d887a529d205fc3ae89bb21da33721ffc4f70eca0c343ae94f117a903769ee80dc859331cc0938b1082070b2459981030eca2c32081c2c9166619540818759166902d601f8b3505922ccc32a86330c762c8c25380b48593195425583ff15c6102c58689c529da0f1c5918799166a2cac054843505920f3456f43ff8caa513c58694a507fd102e32a84ab29da0ffa200c00310d20092109c0a90c86113a08bc6d1022d06060c58181042601fa1ffc75d16690fde1fb90a487fb010c10e401f803e01fa1fbd0a307ae424a1f4d4f718410e663818ca886ef0d5c0e281a686af0db45b8421386ae4c0410943578316060403f88db28d909b62a78596834f0db456a407f80fe0d5c0d3407f834e0d7424f800309021b7c39b8085289e123c1cc80210302062c19c824f04da0f1c96f843302ea1d5424686c5077e092433c928106ee01fc40594730eee09843bc408d885e02321f3c42301190f96212808c87af108404643d5892202321e6c48901190f26292808c8787107c04643b9883a02321dbc42d01190ed6215808c87631a340dd43af8b0613021d4c78309e90d3e0e1834e83f750fc3ea41f583ea07ea02ec05d10c10e2635c8388874b16e422942a790f60a9a1d0d4f100050e6e2ee92f8872f1fac00140a7870a029a1c6c58d00050dce43d93be835f0eec0d741f1816207c21a5c55b0392076a1a0c08d0fc24b1c3ed433788360232162c5eb0abe02bc32e85ab0b060b12199c1750a950c9686f906e862f4d74259895e8613453c8a986a522a10ab619984e115d50a6e15782ad1679083e293808c82ef070c07e83bd024e05dc29d820e82ef0d2c0bb829b0e2217ba166c0eb108e2f020b8c2630ba20a2415a87ef0fda21d492785a082d73b240b891a7030a45cc85583ed02d60f6c29a8a9e82e33b248ff819523ea0234216817124090656214808c82e3469c76491ff02e206140468423239e1774253817f0252065213ac4a9094e093e1668184849b18bc2ac41db8ede1daa0b4c5a50bd612749c0856682a32ebc1b240f382d2256c43f895b0d321a948c8403f800621ec2cb8003069203cc01f93c70b4e16cc03380d91bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x16403c80530f2a016c11885df1e9a3d3c1318311025901e63ca85d91eb101660468053006203a43ca82310476176402c8f6f028a14247a4889b0a0e001a02cc08d00a600c41f380e90f2a016c11885df00b23d7c7b682250a121f1c7a2935300ae055403c405980a60164046803107ce03a43ca805b0bbe185ca128177020604b40de828b0d2a38b49c481c915e105de7b28f4702aa00ba096c0e9284a014c046879500b6177c30b85070206341c7b38f4b1f32098c0964053811a03a43ca805b046208ec2ef85d90bb6169c2e28e4f1c9a395472b803b044a1efc3e3924f104a4aac0228053080e225426181d70206394a017c02f1e7e544a046c177019203a43ca805b0476082c2ee85d90bb6185c30785a7049e1aac9e8847d094e036c9559425061a028c00b856503da02344158831048e112c39f922e83db12f428f820f082a0d7ca23818e82ef03a402d8231047617742ec86171d7e44c43e5909b00b20f840f691e71a0e040c39191de81d3185c12780e900b6177c2ee85d90bb6185c9e890f1239e472c13186ab0e7e2f9c849898107c232f2074c2310bb203a489c805b0bbe434411287c310ee098c2ed8177227503a6074814f808a016c30b824f138a1aac18640e98c2e093c2ef85d901d243f403d8059029e032402d86170b52164485383e103da4824683828116b60ac47948099082507b634f9388829f03a41f3805b0bbe43e42ec823b085a08943e1887704c6176c0bb91fe81d3016c11d85df0bb2176c2e28e951d923b1c01d82250f8e20940a78ec3098603a20a7c23b0bbe3a5402d85d91d8e08943e3882504c600ec2ed8ec9029e032430b818903da16441338e8483db17140f6426789ae1aac39f83e117ce260465e41ed8a7212f407441d780b608ec2ec86171a0e3b6c13182250f8621dc0bbc0450d56167a0a7c23b0bb6398476484c900b608ec2ef85d91d2a3b1c16f8263008a07b206fd1c51d820f9c8f640c98192037a074c045080d037e2ef820b000a016c11d85dd085617648f895130f7e493c11d820b1d82185c2ec820b0bbe08ec2ee842b000a016c118913317320274683828123e21aac087409d889e476202dc2310476082c2ef85dd0bb2176c30b85c500b602748ad917f01d245dc8908ea522d2142481280191fa2062406f815520e9037e284902522f6456c0eb84150a0e460436685f9025a008c31a830a803313240a78018813b02742ef80df0bba0b5c3ca94250c2e176c2ec824f230a462439f93d122ba01148138f7720ee06f42cb81ad0ae62ca204ec17704ce185c11d84850b2202746838755070a1564281874e84cf0f442428b5b04ce08ec1188591013a035414f838b0825099e30b823b090a164426b809d0bba176423b80db04ce341c24080cd006a104e281855884cf25ac2ef805b0bba17642ed861704ce01140f392d307fd099e8b091651e22458c39f82670d222f9a04ec5a90132129c04e42d781be45aa0bbc6170206141c683874e8207141c5ad40b59d82113c5cc9132808b01141ad85db0bb20dcc20980b50c76116a05ac485087e01141af817f0c2e176c2ec8165047617742d48353016a429c4338422816b177c2ee85d90bb6169c3ca92ab10ce37bc9938958808b185c12785df041602d4002841302ca17742ec85db10ce040c8f884470c7618fc791817708ae011408e81210a6a05f46d9417798c200fc5d14103816a032611d85a708e102d621f823b0b4e02d43ca80c90206057a0a2ce5507ce3e4a081c23b0c2e25ac25685d900f617742ed85a90b4e219c955942501324abca6f8167031e05fa064c23b087e02d42468795082605942ee85d90bb6169c31d863f05ae219c6308be1255650940a292af020605dc064817e891b1e542d3803f02bf256495540b58bb2176c2448413087e057c31f863b02ca08ec2ef85dd0bb2176c16b886718c22f842e3896b016202b425f80b502ee05fc29a86ab068105de0bb92db19190b5e30b84ac82bf08ec2ee85d90bb6185c256842d091201ec433853502fe429c246815502be45bc81e8ff50d3e210c16b92cb2411123676e8eab0d3e0f8476d88e7012a341a244d3d1000510b62168ec6890b185c1274483a08642cc0aa8ed089031d3c5ad8d0688cb061467a846508624ebc02784288827185c0c28165087e082c2ee85d90bb64f4423e848119ea104c232921b275e013a240c617030a176c2ee8866882733d4209944f08c911f60c2843110ce11ee2328cf488e30c14071446f8d5a1a4c8b843ff87fe2ee21eac4610d5a1a4c8b183c31d59082e2ec85db0c2e093c9e8820b06360f543ac89c519ad082e30b85d90bb617742d384710416121c1f689d5047610a439f84608417093c237820a8403057424e87a3249208043ae8caf0b064b6496d8c7288e3093c9e88cef08df0f344e2830c88cb1d7465a4461a3960f0c763445f825213bc204c5a70812005495542c385860daa22dc7650365116674183b91d15115e7f782df23e9114e1e1909888a341041e19030889f0f0c8f944498f722c420eac1ad1f861eec0ea4429885247d2222d21507863b6221cc3b907ca3b4221bd2011d8e0edc8fd442f885e3b5c75f83d71db110be21791df076e4792217c3e507ce488a0dac1b50ab110b61f391fa832b0f0c0ca91de885700143f4803b1d7110a68e783c31d91) (ReplayFast.packedGroup 6 0xa2c14690631ea600742368dc7176d04160f7874f0e0a1c0416a810481f7180414885f280bf12ac00184a926c203ec08394990bea090c47b8615003e1d3c283816d0e0250e402f410799f21d3c3aa870105aa1e3c48285c681f74c043a7400f801e022c17040a59e4a453203fc08f00fd007e346801f00d74b6c012401f814a007c08392db028a437c07d894f00720d7c047806b03de23cc95086bd0d7e04162e3875481f7041c0a290df01f6023c4a740fb820e05144a780fb020e13d4a7b814521be007c1af8105113e228441a8777028e121c25482130b1d051e2b792a101ca025c051859501ee030c0c64105820e051486f801f06be03ec27a94f7028e1b749ad92db0ade0e8c3a087970c66163c25483e305c2039436586c70022370c04b80c300da4dd411e818d05f210a207dc1450e7a074a052c147020e007c0a281d125b615bc1d1875d0cba02bc1de86dd02d61ec43da87b70f4a22643f382c1093a36543a080a301f6041431994f7080602fc05284f5075625e40a740a5814a0994320863704be076414a416ba9ee159a0a3c1070eba18e2083d427003f1cf40a3826925a61a0c4c4801f0dce513c4168479093e041c152401f8cee1b9c13484a9105a0fb439c801f13aa10a20a3d2db028d053e0ef827a828f051c395814f06c61b9439e86e7036e1d7431c865d020e0af40df8a1d011e028c3fe80e5108212a40d0841d09a1053e0a286e50e7a19dc373873702e606dc3ae85eb0c7219741de82bd143a53dc3fa915702ea2024142828705063e048e08dc32255051e39e86e70cee1d2c0a592db06ca20ea0a2c003279a031c9bd92df0a22032c96e86810d06065c17684a902860acc38082e10086119a00cc40d003104b62fd8ede820706d412640e987220e742d240c988c247c205ec37f06fa0de41208975048502de2b99104813b062c9fe40938bf60236049862080f301e404685fb0d7a024e0048618811b01e435e862080f301e494d80d700a6429c0468f8b253645bc89c818300c60364049935924021fcc794866b21f9024e94d913924024a6c8d186b12a2d023603c929b00a6060c853806301b2035c303821f0126023410f860701264a6c06c916f1e5243f414791a328760f6c3e187f106da0ae2046c2792316479479c8f9522260f8404682272499024e1179442811b09841f68add177602fc1584079a536036406b807900ca181c44590a71f1645bc81e81ad011a052c0478181044635648d18281060e0f6c0ea408d9e5245bc10f8279051e28cc5658157045e468a03cc0d901ae48047c5916f214e3ca489c80b720790176235814680b74f1c2d380670082415c103809126b614d413683ce80b3472c90083b923e1014e8fd841b2395011634a91688077027476940098b4e00242ef8053047a4f1c1058045000a17742ec85db0c2e0fb401d87c30fe247c445c8059229e1c948bf405984c60ad415c828107ba341c894828b235d014e2ef820b008a001400485dd0bb2176c30b85c504664d842158053085247c48b487c30e7e1aac13188770fe20ae4087864707ba0a043128d07234900ee01d919923ae456c8ed86ab04c60f7416d82cc807700ec05e84d3283e45fc131921a80a700142158429283e4672022c617049e011400483ed01b225ac04780530b4e4f1c2ef85dd0bb2176c30b85a9094e4f440bf805900b61cfc1a981b306961c94837405b8e7e1aac0d98be707ba0cb202cc38f07fe473c2238f2a80a7169c02293c70bb2176c90585d9001201142d393c70e4a468a022c617049e01149b080090bb2176c244805300b21aac1f6914d08163c940d9405987da176c2ec84890ab61ee2029c04500120fb430b85db0bb212249b085a900a6429c2ad81b306a605ec0b780eb0dbe482a029c617094e014c022800907da176c2ec848926c205ac30b830d26c200242ee85db0e7e06cc71781650a621192029c04526c200242ee85db00321c8c392919e808b185c2d38009120500c674283e7212500668ff8ec907ce473a004c05900a6023407480c900b608c411d85df0bb2176c30b85a72556509402280170012017407494250b4e4aac2ec805900a60234118823b0bbe176c30b85c51d3e450c810914721aa00c400c8fcb031201e416781eb0f8e4d4c804815520cd01e62ee85db023e219c127405d8c2e176c2ec85df047608c402d80c901d202340298059284a01142d392ab002e00242e2805d006201e4916904f0a0e001c44d90c680f302342e285db0bb2177c11d80e900b2509402286170462016c06480530b4e4aac00b800900ba00c403c8407103e209c9278785104640242fc80070a0e411c0aa90ba80f3185c2ed85d90bbe08ec118805b019203a4046805300b2509402285a72556005c00484bd099201e482381031f4901e604684c9097a17142ed85d90bbe08ec0748059284a011430b823100b6032402985a72556005c004805d0062024c03c910f1f8a040e0c48dee81271efc3e3924f26a6008c804800702aa141c85d407980621714454405d9d3239f476e8ed70076141c00380230f9a4a0c95888a9080d002603d85c507ce3a6474f8e7d1dba00ec14484c3080e207c413924f00121dcc02e8023012603b40f58edb000e392c73382cf1a221434a238571049d01660a7808c80a70234074879500a60f9c02c8f5701d2)) (q (ReplayFast.packedGroup 6 0x646a518002831f2784001418d8b82000a0c4d3f10005061650f800282f711a4001417790ce000a0bad4df000505ce3c4800282df1664001416da992000a0b5c431000505a6876800282a314c4001414f8a6e000a0a3c535000505162b880028273129400141378b2e000a096c593000504ae2c88002822b15cc00141078006023c0cf41058b36000a07ec0032946023c0c080fd0ee246742108337232d03f6001914d0956036407e919711da4e6495991a323420cb408340fd87ae18848d040fb81f6428c00180fb2946023c07e84ab01b2041483988ed27324acc85390a503ce041e13c839e820b18841fb40fd80061dc421090a1066e424a07dc0032946023c042859b000612ac06b80d925364d849e382210196016c278893504f22cf2074c191031e023c0c040df9d460f948ac40cf819e45741f28ea6819f0edc1eb8ea08197192401f895c818f18a417a40bb8006129c94d80bb22c21a3c8b140c3938a000a059c027097e0acc9a340af858e000a054c5a7275501fe5e9800280334b7400193cd018e503c683923b07a6065c03f8cbd003215c487692b9094e4b2a00cc019196901fe3d780028033000c96f93cd0e7a1b74378937b138a0fec289859b01ae0062035c605004b4aac00fc0670b0d003e1e885768007093c054944f015201fc06180cb0d0a000c06783330d0200dc00f868d25b60094035800f0bd602bc2af858f01d21b7c2b580b30c66197c3a084c7112e49242c5827d1a4a437a059c6810d96185c4248523098e0e041c28331262e0c5c9e084e28153030c06586850006033c199868d25b6009439b806b001e02a432e866d0abe163c074873b0dbe0af41248706815301fc06180cb0d0a033c34692db004a003c1e3882d02fe02a407e812b03860a643d1924910021d4c2c480b28153003c2bd86670be61d442bf88731bf602a2061c0cf019600dc34692db004a01ac03f80c301be04e44c440df801e0b12061c0cb006e007c04781370a661ce430b80f080ff032c3428037003e4b6c035800f06520f1c04d83ed00fe038c0728097018603440368954819f509c065868500d64b6c32e800f0bd602bc06785ab0db600dc00180df21be0414337816881bf01ac06781230b55033e03580cb003e14cc25983290d02023c1af81f7020d032e01b86c70d921764319868d25b6009439b806b001e007c96985eb0cba0ef406583a30ade53dc3aa892708060e041bc830f0ca213d40fc858f04920ca4067855f0dbe33542be40cf8e6e04541af82ff072638da065c0cb25a601ac01b86c90d8e1764007800321be53dc493865103f205a2065c0370d921b1c2ec830f124d02ce00780b30c0101ae346875d00d500862ff89d480270f34843400f87a648fc01093cd018e4b7c06583d3025a0c9c0c280370006033c0098143097e0dd407d800f07f621b406f81cf015e0f342c74013a5b6503c3ab8327030a004c096c7d7028d049e9ba80fb808603ea010d2db064e06140a787e507f60f4ca078757028a0084a8f8037019612fc093836903ea022c4d1812d255a00c601890a2824f053c010951f024d053e1fd82550041049e36d8126828f4b6c0d586fb080104b604580fa80430084193818525b6503c096875700274f3406392dd25be00dc0a1898900260dd430b8113048104b696d86e521f60d94093c86d2109008696d81ab0802049c01086fb25b60f141b3927080434b6c010849f024e06ac200944f0dd212c471f8478824f43ec24f92db035610042b783a30e6e503c247848b092612d412487aa824b1884004927481f7012407240f78182188400483d124ea04b43a740c190e202f6004862081530ef4498405f8bd24caa01bc4ab000602a4a7b80fb09560494054800325b603042b7801f097a53dc02f873b03821cdc254848704920eec3ae8127015e163c0e682130c8610d4417883903c22b7c40487ad0fbe1b6415d82bf035209bc19480f7006e078c375830325ba1f8c3ab86bd0179049e3ae80af0b1e0734267855e81831d7432e40a9824a12ac254805f090e0304a46882d091e10cc23a8435015226ac24f40c189560f1ca7b8003024e1e640604127a5b612a40bf84ab00be121c0a381c3029e13dc27e8521086a02fc09381b0829f12ac254817f028e070c1df92db024a15bc1d18737090e0924a13814f03c222cc21a83f2829f15ec3d58662828f0f1c3cc84a9024a12ac02f81470af617cc2bf864326f64b743f192df10da142c35e86bb086d051e25584a902fe03f496d83c729ee049402f812b26f64b743f192df0eae21b404d850b0d7a068c69e89888257182c28a86df10c50496255868d00d504162c181c3024e364496c40fb842e100a02fc4ab00be000ca2786fe8143092c45e829e80bf513c02f86bd04ae12ac00184a90d1a121c092810502fe1b6c2b6801f0d0a1a0434192db004a051c86f80a11b9e41bc0f181ef03e603ec19984c7127206ba050c4b300be1a1435e86bb09520d946a388f101b2077c0958151014213941b741478fc61d5c4ed41058956007c047805f0d7a04144b181378d0214cc2598107898e2422082c05f0956007c34292db0a6612cc1b7405fa9de017c2558003020a0cca02fd2dd0956007ca27805f020a041c299823f28e61c143808137027e0b540ee83310ea9041e96d86e50502437c1b28325211e) (q (ReplayFast.packedGroup 6 0x2c4057815d03d2035c7aa40b199f200940a38098815b53bc67c802502d609d401b830d181625fc0b2807f184902ae0f483e105c901be13a814700dd026600d81a30fc60112012c017004901c600b90a700ab3bdc2239092809700dc0a780af02d604440ae4045806e09d403780af02d605741fb4031881a051495c402f82560034005843d2619006e02285fd0e9d005e09980d9006e006c09580170062007c17580e907ca0edc84b401f8bfe023200bc01b005e04ac0a2887b0266036413a80370346007c0658673255602c4077801700e2054c08d92af03e20d740dd401f826604ac06c842f019e21ec13a803707c21aac0b58141003202c4056815d02fe22c40258153003e064a00dc27500364f040da825d003602642d880d9026600dc02a808d03d1015600d81b5013216c413a80d90266011417280550147051c0bf405584ea006c9e080990b620154355816b0aa600dc1f08019065601d202ac0d904ea006c06393c1013216c402281332412015434f816b01b2006c13a80c702664f0404c85b1008a482402a869f07c200dc00c815c80ab037c8c54045806e023200dc01b005f00dc07b401b805e155409980d9026e006c43781e8803704dc0d080af003600bc2aa80d900fe05d49b4850300aa059c05584f901aa06f409980d904ea00dc022407584ea00dc40a815d0c760b4202ac0d90266015406a81bd006e1aac02fc16b02b9015675180df02aa40a200fc01f00bd0116022805507c23dcc06f851a80ab01540d6903b01be1ac405b40559f123dcc35880fd1f0501163678448803709d401b80cb008a006c04a938d25a5011601b82750175006e00d80ad016209c4139803f04ea04dc01b80cb005e155406c80d5028e01fc0ba936911fe140c05793b1025e11cc03a815b0586086418e401b805e035400d81370a0a06f200dc07f005e18cc13a8137006e19cc06593dd2556036409981e90aaa12bc0d0851f0266028c13a8037090e02bc6998423102a05749b4856502ca26bc21a88330036213436c84cd072e21442d7814d055e408a017c559000218cc09b855900020dfc1c2819701b203540518275006e0fac3a480450162011c0ed8141038a34146a48d9f1b361aac02a8263005e08045f340458ab20dfc1c283eb071606640cd819704ea00dc01380b904ee03040c4811903de188402284eb026a0fe46d74119818206242ac819b0332009c1bf8749026600dc09d81190c460112060c559033606640138385006e068408d80c1008904d61bf838507d61c8401b8621032e36d41bb8e3a808b15641bf838507d6065c09980d904ea00dc057804525da07a409a815c8277062450a41358d621a8c3a6413384ea01fca1f4045888605fa01dc3d5007603241ea8044816b44cc01d80b517323ae2090cff902c246aa088c1cf0031042e085909c821f47d48e783b92409042e85a83b92185041e73b8e75077239ea078c04f10b23ff2074c0e905d503be182936113ce036a067c0cf22be460c1f38ea881d342e41f390988177032c04640738bc21ffa02fc14725b6017c03f813d00de144c038805b00e600dc05d93612556169c065804b040e080c02380db0662028400840bb86864d8412084f906c609aa02fc05f00de012c02d80e9032601fc955860901760a8c1b194a7012a004202fc13f01d201fc957401f80b610bc0be805f006e01bc98282e905de044408582f706e617b4435924106aa0e2c1d28417003e4f742e389a680bf01bc02d80e301ca03c4036809704b21082025c05f009603a202fc05b00de08b40be851300e20d7c9b092ab0482143c95981c128a6071a025c06f00b6064c1af805f0b66169c304860d025209040258209007e1bcc0bb80bb824203bc28c405f80de017c9554073884203c202fc05b03260d7c0378015002e002c00f807304824acc0908145096604ec0bb935f007e017a037c05b03464acc05d824500de1db40be947280df016c09981a3256602ec120824506b20d84083835f01d201bc087940f2532169c258840c821f068c95982410362003402480db14920a0421b81a3256604cc01b81b10052012406d8dc3026a0d041f8818101d6043c82a81910dc20f24888419185c632d20c0c4370d4e1a549014135828a06fc0c284b30596233a083c05b0c66118c8d980c7000213740df40bb835602ea07dd431091102ee02d81a3017606240fd40bb80b604cc01b867310d610da05bc0fd205902268b8869122dd0216355805280b7023c0448085032202dc0e880fb006e035c06c92ad278e088402d92350b4e032c13c8411020e02ec14d8b3f05562d3205dd29b006e4f1c065841901b2016c13c80bb23160b2c43540bb87ae02ea083c279103a2dc45ab8b49056e0aa46e540fb811e02dc083812d10f6067c0c089d50c1204d205bc189011e060405b919f07da064446b8105006e02dc07d808f020e10141ed81d306ae47720e9c0fb0322235c083840507b6023c0e940fd81fa32d2083c1070209074e5b6816516d503f60b2830c816f03f407d808f030206241f6808f07be02da0e8c08f05a502de1e48b6c800702dc001405b80b6000a0e6c3fd000507069e78002837f5074001405180a2000a0dbc6ed000506d613680028363087400141af89b6000a04ac095000506ae37a8002835310ec00141a1a8da000a0cfc7710005) (ReplayFast.packedGroup 6 0xe9038003001e47dc1dc91d08007005402a920702964d5c007802d241e000c39491a88007010ca4b88d704fe01f4880913d22ea001c8fb86a5087e05c47c6806101a60244796844d000616fc1ba8281030e0072016c02d240e13a47fb805526ae05340b0920f207e46a4879807d046a44f4880917501da1efc92787f31f1a06740698f2c80ab481c0078ecb076a47da029c1390119012e007816901861082022c00f22d100e61fd815c806f05947f4403580ca4ffa017c145022a50fa012c00f01c5006603293a2802f003c94086c8802b0414007c07f006e0054049800f006e09d4065808d0029003e00b801922de006400780170d2245c200cc00f0d56003c34f9209002f005400b93c90f2a036a00ac00f005e0054012806b006a00648c54025802a00bc00788a5004900d600c869f24650096017916c802b00bc13a803701960054012916c802b00dc13a80cb004a005401c802f001e1a7c901402f84ea0054206800f006e00d431980cb005e00e613a803724d200fc0404035801e00d401c807900d61ac406f40398d46003a01ac00f0032003c3588697232100be35886972322118c8b183e51d5a4f1c8b840198d221aac351918c802b16a42d38037002a12043aa8379003221ec07c4019802e00543aa837904ea003c01b8481017a0e0c4ab8673006a0064a7792dd25a616a42818147005e02bc20780391f2e19ec03a9208807309d400780370ce60ab43dc800f04ea0abc0e4807107fd00d62d38275060a4f1c0af4019803202140444019a58e235c0c08340802b09d401a8015259600dc68380cd00321204022804b025601ac01c404b806e341c00c8035019a09d400a92cb090201141e88017009600e406d8da7070e0df41c585030205012e9b0829f07161432022c3d110f6135c053817b0ab20df41fa8da726c2140c0d14035806a169c2d482a710f6135ca5e800f05960db40a38017023a4b6c1b285cb1e3e422a01ac0371a0e4a0404a8019001e024c01a82e503d20f843dc4035806e341c04a800f006a023c1d8403581ae00dc0498d07250200e404a84810256005c01a801907a216a4007827509764b6c28185591b9210f404f829f043e441c02290850542172c6b590a6808b00dc0578d07281e003c03a82d100f2178418085cb0ebe086a01cc019006e341ca0780930346016c1fb80af012a048c03a80530bc247fc00dc2d10dba108a00cc0371a0e503c00b8275081e0634006800b259600d4940801b0ab20254095801880370634a078037012a00642818480803309d446b81fb258e118c0078037016e0d0421b82af0d4e0c543c083c92171003e01c82750096006c01b80430822179c3f1806b008a01bc0578019002e4acc007816b02ba02b2025c27500724acc00c800f0036005c01b8055123a017c683840d009602b202fc01701b6006c01b827500724acc022805500be006448e848900d601bc057827902d60a04a07886b02ba41ec77d905b0b7e430202fc241048a370c18f83230ea5015600b80db008a09d401c92b3003600dc02a8241048a370c14e83211a0e04a40a94055808a006c0358019086e005c01b803904ea4acc13c805507e212244354055802e006c022806b003210dc01b803900de09d4959827902d601540b1836b1bd221aa02ac017003600dc022806b003210dc13a8039256609e407d886a8073006c00c8037002e09d4186800f00d6026403c803900aa0f840524039803600dc00b8275061a003c00c803900d602643f18079031602bc02a803700bd026604980aa808b006c01b8092807300e400d8037008a1f8c04981a2808b006c01b80be807301ac00d4019803609d401b80cb271a503c1e88b5b00324ecc3398d4310f612841be8039008a137ca334039806e006c13a80cb271a0f4400c8673071a03ac5ad887b09420df46a193b3281e003c0b58507028e02bc0ae834703d2421406b9107053d006613a80370036032c9c68b5b07a2503c007816b002e00fc0e58039071249a407585e3003201140a380af02ba0d1c84281e9220e035c1fa4019a6c20282007c01b00d602640b58037003202ec007803704ea05ac00c8099003601ac05880fd196a051c057815d1bde4bca007c03704ea05ac00c8099003601ac05880fd018204ac0a380af001e16a425d92db059205240ae900c801f00dc0a380af02d6006400d8275061a32bc21a8679090e2c4496d800f05920ebc60540c1806e05ac00c8099003602fe03580bb81260112035c01700d502c60bb8151016200dc0c29275008902c62d385db004a011204cc275013201fc3b64099813200dc13a801b26f24acc0b58017039a06c406d8153001a1ef41208b70813300dc00d8099015e09d4959816b0032005c0a881fb08c6057405d4099802e051c02d80db09be4de4037401b80fe00dc00d8cf9004a026403780af02d602c400c801704ea057495981fb08c602ee49a83a8816f09d401b81fb11ae118c0a08436816302c401b8cf9004a026413a8017016e051409b40b7a5660fc446b834108c60f8405640b1806e006c67c8025013201bc05782752566005c48e807f08c6073c056c279126a12243ae8be6813333e401282750132028c96e816b006e057400d8cf9004a02c405580d7015a0a0427880650c9a4a62058c0ad19f2009400d816b006e00645888caf017e)))) (q (q (ReplayFast.packedGroup 6 0x540c7881502d2278c0428043011a1d3c283804c811b00240b489e30d721a044248523098e0e041c186d70cee23c402684df01ba4a02021c16913c64b6c1b48251045617fc283861f0e9e1d4c2ec85df2502171c9ee8042810b0204007816925b601ac0bf818f102a020c04286c70d061a049e4808906d209441b8861f1b92378c4e08fd881134b6c004823b0472212429184c709720e041bc851d0dae24a417d8676810b4b6c0bf863307121764000874f0eaa249c67c861f00e60e041bc8629047608e417e85cb035e27047d640838102003c035817f01064b7c40a86c90d0605a44f189d5083d020e00a86cb0092020c0c7850902fe20549a48169081e107a041c215267617949974081861a1d941cc407d8bc2045a03dc07b0d3a1abc8c6407ba2f21a5c8be407986f60e040bd401f809a007c0224057801e1b2c00e82dd00ad00ce03f807b002a003c03592d309f252f41e389890a0e4b6c39c809b275e0024019867700f2043a019c00f00f60054035807f25a6262439c84f90a0e4ebc004811d18ae00cc53f407b82da01a403d806b02fe06cc1d1800f02d24b6c0c78cab18da0d3c585407b80d605fc007834d0eba0fa466b8395039e1e4c5ed8b8b076632240b4818f19d20d3c59740798dc21b7c674404384f2010a03ad3dd2692020c0a44043865a010a02cc151001e14240d28059287d01c60b6817e80df0d341a28baa80d7003c0a38104809b01348504069801e0d22016c02d029a0072032c73f084d0116149804508b1017e16e841e806703fc00e402da06e017c816402380461abc35480328047008c016405f877240ea02ecff90d623f4202bcff31cc20ed47f7404980ae43cc03f80e500924eac282943f01c601a43c6939a80b31174071806900b9015e02b807f03060cd427f803d00b605fc02f80e10a1206e400e841f02c200c402c8799093101660c1805880bf060c19a803d0a12017c1fc841e80bf003404a820c80b704540b7405987960da200ec01d1fdd015e28481a480ab041c22883e5076a40ba022c293076a114a018c0312339006600c9168807700ec0224053801e038c07080671241013684983c31d09010e0ac83fe807745641dc916c806b003c364847f0d8d00c68cb83b92341001e01880c3001605fc08e803b000e0f2c01880c302fe003c0b7909310f619dc4518428800f00c4003800f006a0d9c1b2800902e61584214804f13121b1a01dc3c308822704730403587da172c8cb83c31d6500c600785ff011a173c3634019a2b20f0c7514007800e003c00c80f301c6137c01881a48047003c35180228063003c00380e5005e05ba00cc0070d1a003c049808d0bfe049c01d40078d1a003c00c8031006a010ca9e8125011a46b4003945305b1010e0078042806b00c400c800f006a010e02c929b01e500d600c868d2a7a0494049808d000e17fca29916f0d420cf4389923880671ad48c5403180320e6c01686b503f900b6007917b0d62485200cc6a30d52003c00c839b00471aac8bc4019801e006433b802301e600b435686a5253645b2016c0190cee008c355800f01e64a6c02240238d1a003ca9e81250126023408685ff08de008c34a93bd229d008e8d78713243d0066346800f02e600fc0a380af005a022c018953d00320494049808d0bfe514c237874506f60de408e832f10be172c34a80231fc100c60b98147005a021c00780f300621a94353928122d100c600780f302e6051c016808700621ab4940916c8063003c0798173028e00b4043808b015e47548bc90b100624d6401a8365000a44fc18382250f7e493c10891ef09be3e3a018d1ab0242055c9929040805b1a34007862106d616b418486a70d5a46aa011c5bd10b20abc14b400b8046002c00780c902d2049a011c00f00163b1c8f883b52401002e0078023001610e4222402b83be23c2011c00f00fe50949569361001604142838147000e37bc01183c32282410c7fd83130e3d008e2ff82051caa137c363808c8017002c019804d005a00c49b0914500f600540a385090a0e4124003831300461f343e892b1268614040a88229273609fc8018f3922261e1c01585c50b4e07ac95582cf023d00c60168043001500b60058033009a47940168feb0bfe509481993612262023409c91d7032a141c38f8313000d00b601991e50bfe002c029803323ca4ab402691d7032a051c0a88dee801700cc026807b00164794a12800f23ae00b40ca400b80aa06c4006800b255624042d38030805b051c016817e809b00cc75f8ed90bba17fc02180c50821010e08a85dd00f64ab400593ab02a2376422a812c8067010c75f80150a1200cca1a8167014500ce0a8827f1d3217342848e7d0a0e001c280807b2736392c9b080331d3e008c3e692b103d60b3c3878edd26de0d0a021c043002a01341da807b0a12015ca1e848280af50d40b3405588be1db2026c3b7076a0154909807b009a0514259855908aa1024208800d00162402026c84526c2450c12d8f3700f6045422a85590a1a143c00390470626008c3e887d326864d4c11489cd1ffe3e4c02680a9060901561da807b014650f40a381510a0e142413f8007208600143f4936100ae17348a0831300461f343e892b1268607ac1148131059e3fec07388e280870ed400791d6805b40cc84d81551d7d00767f983b91fc9) (q (ReplayFast.packedGroup 5 0x1ac000818f0046000c006806f0d8e17ec34093c90066005c00e83cd02d24b6c044837106d24d3c30f8dc923623f648d68de300c9008e03580ae802f05b4000400380d6003c001805b02fd000e00780010d924a6c0078017002a05a400083a10d960b740068003021e0fec00d4003802e0054000800f0d9605a416e803b07c201bc01883a1018600740b7854d0d921a3403e867726ca0fbca2d80030a3a0b3c178825700ae018c024808b05720d543f781432562108c38a810102ca079487a40178002003c365801700fe0b7420f806b0002003c01186c8802f005c000807f001e017c3654017810e005c000400d80020054035800f07da05a40b683a102fe235c006808b275e08ec2b0811d005a141c28494a7006e21e40854037914600dc0a68fed1ffa0ee48024037a09a40d41dc9044805b01ac08e800f005a107c08788a30f22050c45a400d801e00040b6800d01c200f4a2793dd00a900360308055001a0254000818f01a1008e26f8052800301fc011800100d602bc00a806f00ee003c1a4851f08f600dc01c8178806f0e5402c4023800200dc03580af001e0fb40b493af04760d24061811d10b21584078804f11ae40141dc8fec800300dc03580af002a003c02080230c6600040338169275e06a41a480c3035e010c18d805d0eb2109a033c015006e0104011800f00ce01ec03f82dd253600ea033c02300d602bc00786b10d6a1a7c90b862706a601fc16e91d501860d24858842501010106043808b00de003c04e8093067e453c34f91ae806f01bc0078621006e008c18c801500fe0b7403583711b92003c3108049015e0d24061802d025e19cc0388067008207741a893b4806f005403f806b06e237240078621009202bc28f806f00ee2e3c07f8083018601e446b80370619020e03580af00de2dc41ca817907c20f6441f407980d602bc0078349294e2e540d383a3021101c6035836b06ce0f041f59289074e19ca037c3390e5e1c6496d8071001e01ac1f680af02d2172c1a6834518e61d640d9807906760e3401f83ad07a201bc07b825317ee0aac01d8507231d01c696d806b001e05a458a85cb03fe01c41a6834518ea31bca7b8bf7031e2c040e185d30f46492496b803280e301ac038407d8c4e01f202cc3a3197900b6016841e8083019c020805580d60242021c01d061a010c00f83ed2a7a008ca278672803f0074186806b02fe003c0b480150842039407b801f00b2020c0aa8054810737c435a86b11d9d0076021800f078e13e4969868d00d605fc00a83ed02d206dc28389e303524edc3cc855113124b6c0d789c126a2002400e4043801e01ac0bf80810106) (ReplayFast.packedGroup 3 0x12e428e800100d6003c061807501c900360008013002a01fc006862107421acc025806b001e0394071804d003210a400d86b90186002c39f83e1036601441fd80970022513c05c401b801e003431083a101861b1c01a85d9002f194c4934013801e0084006c0150096003c00180e3034a137c12e4005801e0004072800d000201ac007809702d205bc061887b005e02e44de8029008e004c0d28019003e03dc363803326ca0f3421480b5000a3fbc16f85d51469004e12e8014801b0094000c069000600b42ec801500021ae43a7937f0476141c00b801d001e063c011800d00de05a403991a70066006c009402d801e))) (q (ReplayFast.packedGroup 2 0xa002c04b001e0014001c0030349001600386b9001a003c000804b00de08ac1188009002e0012003c0010016003c006804b00d601bc1158237002a054403480110ac205b41ad898101ca10a40bf89bd000e1cfc2138fee8023003c3638001009601ac037822b001a00240c792db0d02131c1b2802b1092) (q (ReplayFast.packedGroup 1 0x54428085b30b4e09041218113004e001c08e82090dee02cc01f8037015d001e17382f301e90016001800f0f2a038a001c003000a03da001c04b001e) (ReplayFast.packedGroup 0 0x4001800d00960054035800f01ca038c04b806d000a011428489d526c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35626 : (runProg 6 (evenMask 217) (s35626,get4 s35626 0) p35626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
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
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h35 h60 h64 h72 h78 h80 h88 h100 h103 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7275,(R u1 Z3 1)⟩,⟨Z930,Z4615,(R Z7782 u35 35),Z930⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z6518,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3826,(R (R Z7432 u80 80) u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1148,Z4984,Z1148,Z1148⟩,⟨(R Z2000 u35 35),Z5675,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u127 Z2815 127),(R Z6782 u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z474,Z4212,(R Z7537 u35 35),Z474⟩,⟨Z1357,Z5247,Z1357,Z1357⟩,⟨(R u107 Z2217 107),Z5962,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z6948,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z599,Z4415,(R Z7665 u88 88),Z599⟩,⟨(R u93 Z1489 93),(R Z5385 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6214,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,Z7125,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7327,(R u65 Z30 65)⟩,⟨Z980,Z4695,Z7813,Z980⟩,⟨Z1832,(R Z5564 u103 103),Z1832,Z1832⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z6590 u35 35),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z244,Z3878,(R (R Z7453 u35 35) u80 80),Z244⟩,⟨(R Z1196 u88 88),Z5010,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5717 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2850,(R Z6819 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z510 u78 78),(R Z4260 u20 20),(R Z7570 u88 88),(R Z510 u78 78)⟩,⟨Z1394,(R Z5277 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2254 60),Z6022,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6987,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4462,(R Z7699 u35 35),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),(R (R Z6303 u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z7181,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,Z7371,(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z4930,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1936,Z5606,Z1936,Z1936⟩,⟨Z2752,Z6682,Z2752,Z2752⟩⟩,⟨⟨(R Z321 u8 8),Z4078,(R Z7474 u80 80),(R Z321 u8 8)⟩,⟨(R u29 Z1267 29),Z5038,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2146,(R Z5759 u100 100),Z2146,Z2146⟩,⟨(R Z2887 u128 128),(R Z6848 u35 35),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4316,Z7607,(R u107 Z548 107)⟩,⟨Z1419,(R (R Z5317 u20 20) u100 100),Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z6090,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,(R Z7038 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4526,Z7727,(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1580 93),Z5460,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6366 u35 35),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R Z7203 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R (R Z7411 u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨Z1961,Z5636,Z1961,Z1961⟩,⟨Z2774,(R Z6755 u35 35),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4107,(R Z7505 u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1328,Z5213,Z1328,Z1328⟩,⟨Z2173,Z5809,Z2173,Z2173⟩,⟨(R u60 Z2962 60),(R Z6889 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z577,Z4362,(R Z7647 u88 88),Z577⟩,⟨Z1456,(R Z5347 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2332 45),Z6162,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3280 64),(R Z7083 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4560 u100 100) u103 103),Z7750,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1626 64),Z5492,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2553 113),Z6438,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,Z7244,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7285,(R u1 Z18 1)⟩,⟨Z934,(R Z4635 u103 103),(R Z7787 u35 35),Z934⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z6543,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3840,(R Z7437 u80 80),(R u72 Z178 72)⟩,⟨Z1154,Z4991,Z1154,Z1154⟩,⟨Z2031,(R Z5685 u103 103),Z2031,Z2031⟩,⟨(R u127 Z2831 127),(R Z6786 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z483,Z4227,Z7542,Z483⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨(R u107 Z2224 107),Z5978,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z6956,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z607,(R Z4430 u100 100),(R Z7670 u88 88),Z607⟩,⟨(R u93 Z1494 93),(R (R Z5393 u20 20) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 Z2452 64),Z6238,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3372,(R Z7139 u35 35),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3652,(R Z7337 u88 88),Z35⟩,⟨Z1017,Z4704,Z7821,Z1017⟩,⟨Z1836,Z5579,Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4056,(R (R Z7457 u35 35) u80 80),(R u14 Z267 14)⟩,⟨Z1203,(R Z5017 u100 100),Z1203,Z1203⟩,⟨(R u72 Z2072 72),Z5723,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u64 Z2854 64),(R Z6823 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z524,(R Z4270 u20 20),Z7580,Z524⟩,⟨Z1402,Z5283,Z1402,Z1402⟩,⟨(R u60 Z2258 60),(R Z6042 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3067 60),(R Z7004 u35 35),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4487,(R Z7703 u35 35),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R (R Z6314 u35 35) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R Z7189 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,Z7383,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R Z4937 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,(R Z5612 u100 100),Z1945,Z1945⟩,⟨Z2757,Z6724,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z329 72),(R Z4084 u100 100),(R Z7481 u80 80),(R u72 Z329 72)⟩,⟨(R u93 Z1292 93),Z5052,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z5770 u100 100),Z2156,Z2156⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6853 u35 35),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z559,Z4328,Z7625,Z559⟩,⟨(R u60 Z1426 60),(R Z5323 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2309 45),(R Z6110 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7063,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z783,Z4534,(R Z7735 u35 35),Z783⟩,⟨(R u93 Z1590 93),(R Z5468 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7215 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7419 u80 80),(R u65 Z125 65)⟩,⟨Z1116,Z4967,Z1116,Z1116⟩,⟨Z1966,(R Z5653 u100 100),Z1966,Z1966⟩,⟨Z2778,Z6760,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z4116,(R Z7510 u88 88),(R u1 Z408 1)⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨Z2177,(R Z5821 u103 103),Z2177,Z2177⟩,⟨Z2989,Z6898,Z2989,Z2989⟩⟩,⟨⟨Z581,Z4372,(R (R Z7652 u35 35) u88 88),Z581⟩,⟨(R Z1464 u124 124),(R Z5358 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6179,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3317,Z7092,Z3317,Z3317⟩⟩,⟨⟨(R Z906 u20 20),(R Z4576 u100 100),Z7760,(R Z906 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5510,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z6458 u35 35) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3542,Z7251,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7300 u80 80),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),Z4654,Z7797,(R Z957 u20 20)⟩,⟨(R Z1761 u100 100),(R (R Z5543 u100 100) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u60 Z2645 60),Z6554,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z191 u100 100),Z3861,(R Z7442 u80 80),(R Z191 u100 100)⟩,⟨Z1165,Z4998,Z1165,Z1165⟩,⟨Z2036,Z5700,Z2036,Z2036⟩,⟨(R u64 Z2842 64),(R Z6791 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z499,Z4238,Z7549,Z499⟩,⟨Z1377,Z5264,Z1377,Z1377⟩,⟨(R u107 Z2231 107),Z5990,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3055 60),(R Z6972 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4439 u103 103),(R Z7678 u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5408 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2472,(R Z6258 u35 35),Z2472,Z2472⟩,⟨Z3405,Z7149,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,Z7356,(R u1 Z39 1)⟩,⟨Z1024,(R Z4921 u20 20),Z7830,Z1024⟩,⟨(R Z1843 u35 35),Z5589,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2731 u125 125),Z6630,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z285 72),Z4063,(R Z7462 u80 80),(R u72 Z285 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5024,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2089 45),(R Z5730 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2858 64),(R Z6827 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4280 u20 20),Z7592,(R Z536 u43 43)⟩,⟨Z1409,Z5293,Z1409,Z1409⟩,⟨(R u107 Z2269 107),Z6058,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7011,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R Z746 u13 13),(R Z4514 u100 100),Z7709,(R Z746 u13 13)⟩,⟨(R Z1552 u78 78),Z5449,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R Z6330 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z7193 u35 35) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3715,Z7390,Z87⟩,⟨(R u93 Z1082 93),(R Z4941 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z5620,Z1949,Z1949⟩,⟨Z2763,(R Z6736 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),(R Z4092 u103 103),(R Z7492 u35 35),(R Z352 u103 103)⟩,⟨Z1309,(R (R Z5198 u20 20) u100 100),Z1309,Z1309⟩,⟨Z2160,(R Z5784 u100 100),Z2160,Z2160⟩,⟨(R u113 Z2921 113),Z6858,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,Z4336,(R Z7637 u88 88),Z568⟩,⟨Z1441,(R Z5331 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R Z6123 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7070 u80 80) u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z790 14),Z4539,(R Z7739 u35 35),(R u14 Z790 14)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5476,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2529 49),(R Z6402 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3503,(R Z7230 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R (R Z7424 u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1140,Z4974,Z1140,Z1140⟩,⟨Z1972,Z5658,Z1972,Z1972⟩,⟨Z2783,(R Z6767 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),Z4195,(R Z7522 u35 35),(R u65 Z446 65)⟩,⟨Z1346,Z5231,Z1346,Z1346⟩,⟨Z2181,Z5843,Z2181,Z2181⟩,⟨(R Z2993 u124 124),(R Z6932 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z585,Z4380,(R (R Z7656 u35 35) u88 88),Z585⟩,⟨(R u29 Z1473 29),(R Z5369 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7108 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z921,(R Z4590 u103 103),(R Z7771 u35 35),Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6474 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,(R Z7258 u35 35),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7305 u80 80),(R u65 Z26 65)⟩,⟨Z968,Z4666,Z7808,Z968⟩,⟨(R (R Z1814 u100 100) u103 103),Z5552,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6574 u35 35),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7447 u80 80),(R u65 Z227 65)⟩,⟨Z1174,(R Z5004 u103 103),Z1174,Z1174⟩,⟨Z2044,(R Z5710 u100 100),Z2044,Z2044⟩,⟨Z2846,Z6801,Z2846,Z2846⟩⟩,⟨⟨(R Z506 u78 78),Z4248,Z7559,(R Z506 u78 78)⟩,⟨Z1383,(R Z5270 u100 100),Z1383,Z1383⟩,⟨(R (R u107 Z2238 107) u111 111),Z6006,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6979 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,Z7689,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z6278,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨Z3427,Z7168,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R Z7363 u35 35),(R u1 Z44 1)⟩,⟨Z1031,Z4926,Z7843,Z1031⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2744,Z6658,Z2744,Z2744⟩⟩,⟨⟨(R Z298 u78 78),Z4070,(R Z7468 u80 80),(R Z298 u78 78)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5031 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 (R u107 Z2121 107) 109),Z5743,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2867,Z6840,Z2867,Z2867⟩⟩,⟨⟨Z543,(R Z4296 u20 20),(R Z7600 u35 35),Z543⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨(R (R Z2294 u100 100) u124 124),Z6074,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7022,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z767,Z4519,Z7720,Z767⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7197 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R Z7404 u80 80),(R u1 Z91 1)⟩,⟨Z1096,Z4955,Z1096,Z1096⟩,⟨Z1954,(R Z5627 u103 103),Z1954,Z1954⟩,⟨Z2770,Z6748,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z392 72),Z4102,(R Z7501 u88 88),(R u72 Z392 72)⟩,⟨Z1321,Z5208,Z1321,Z1321⟩,⟨Z2165,Z5797,Z2165,Z2165⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨Z572,Z4351,(R (R Z7643 u35 35) u88 88),Z572⟩,⟨Z1447,(R Z5338 u20 20),Z1447,Z1447⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6142,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7077 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4548,Z7744,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1616 64),(R Z5484 u103 103),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,(R Z7239 u35 35),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3816,(R (R Z7428 u80 80) u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1144 u88 88),Z4980,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1976,(R (R Z5664 u100 100) u103 103),Z1976,Z1976⟩,⟨Z2787,Z6772,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z465 14),Z4202,(R Z7532 u35 35),(R u14 Z465 14)⟩,⟨Z1353,Z5240,Z1353,Z1353⟩,⟨Z2185,(R Z5907 u88 88),Z2185,Z2185⟩,⟨Z2997,(R Z6938 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z591,Z4402,(R Z7661 u88 88),Z591⟩,⟨(R u93 Z1484 93),(R (R Z5375 u20 20) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z6198 u35 35),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R Z7113 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z925,Z4603,(R Z7776 u35 35),Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5522 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6498 u35 35),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,Z7266,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7278,(R u1 Z4 1)⟩,⟨Z931,Z4616,(R Z7783 u35 35),Z931⟩,⟨Z1735,(R Z5532 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z6534 u35 35),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3829,(R Z7434 u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1149,Z4986,Z1149,Z1149⟩,⟨Z2001,Z5676,Z2001,Z2001⟩,⟨(R u127 Z2818 127),(R Z6783 u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z475,Z4219,Z7539,Z475⟩,⟨Z1358,(R Z5248 u100 100),Z1358,Z1358⟩,⟨(R u107 Z2218 107),Z5966,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u127 Z3038 127),(R Z6950 u35 35),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z600,Z4422,(R Z7667 u88 88),Z600⟩,⟨(R u93 Z1490 93),(R Z5386 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6218,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R Z7128 u35 35),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7333 u88 88),(R u65 Z31 65)⟩,⟨Z985,Z4696,Z7818,Z985⟩,⟨Z1833,Z5567,Z1833,Z1833⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z6594 u35 35),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z247,Z3879,(R (R Z7454 u35 35) u80 80),Z247⟩,⟨(R Z1197 u88 88),(R Z5012 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2056 u8 8),Z5718,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2851 64),(R (R Z6820 u35 35) u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4262 u20 20),(R Z7575 u88 88),(R Z511 u78 78)⟩,⟨Z1395,Z5278,Z1395,Z1395⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7001 u35 35),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4470,(R Z7700 u35 35),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5436,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2497 49),(R Z6306 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,Z7182,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7372,(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),Z4932,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,(R Z5608 u100 100),Z1937,Z1937⟩,⟨Z2754,Z6683,Z2754,Z2754⟩⟩,⟨⟨(R Z323 u8 8),Z4079,(R Z7476 u80 80),(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),Z5040,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R (R Z5764 u100 100) u103 103),Z2150,Z2150⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6849 u35 35),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4318,Z7613,(R u107 Z551 107)⟩,⟨(R u60 Z1420 60),(R Z5318 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2304 45),Z6094,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7050,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z778 14),Z4527,Z7730,(R u14 Z778 14)⟩,⟨(R u93 Z1581 93),Z5462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6370,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,Z7207,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7412 u80 80),(R u65 Z116 65)⟩,⟨Z1108,Z4961,Z1108,Z1108⟩,⟨Z1962,Z5643,Z1962,Z1962⟩,⟨Z2775,Z6757,Z2775,Z2775⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4108,(R Z7506 u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1329,Z5215,Z1329,Z1329⟩,⟨Z2174,Z5812,Z2174,Z2174⟩,⟨Z2965,Z6891,Z2965,Z2965⟩⟩,⟨⟨Z578,Z4363,(R Z7648 u88 88),Z578⟩,⟨(R Z1461 u124 124),(R Z5348 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6170,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7087,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z883,(R Z4564 u100 100),Z7751,Z883⟩,⟨Z1627,Z5499,Z1627,Z1627⟩,⟨(R u113 Z2554 113),Z6442,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,Z7245,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7296 u80 80),(R u65 Z19 65)⟩,⟨Z936,(R Z4636 u103 103),(R Z7788 u35 35),Z936⟩,⟨Z1756,Z5538,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3854,(R Z7438 u80 80),(R u72 Z179 72)⟩,⟨Z1155,Z4993,Z1155,Z1155⟩,⟨Z2032,Z5688,Z2032,Z2032⟩,⟨(R Z2836 u103 103),(R Z6787 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z488,Z4234,Z7543,Z488⟩,⟨Z1368,(R Z5260 u103 103),Z1368,Z1368⟩,⟨(R u107 Z2225 107),(R Z5982 u88 88),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u107 Z3045 107),(R Z6959 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z611,(R Z4432 u100 100),(R Z7673 u88 88),Z611⟩,⟨(R u93 Z1496 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2453,Z6242,Z2453,Z2453⟩,⟨Z3375,(R Z7140 u35 35),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,Z7347,(R u1 Z36 1)⟩,⟨Z1018,Z4714,Z7823,Z1018⟩,⟨Z1837,Z5582,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6614,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4058 u20 20),(R (R Z7458 u35 35) u80 80),(R Z270 u8 8)⟩,⟨Z1205,(R Z5019 u100 100),Z1205,Z1205⟩,⟨(R u72 Z2076 72),(R Z5725 u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u64 Z2855 64),(R Z6824 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z529,(R Z4272 u20 20),Z7585,Z529⟩,⟨Z1406,(R Z5285 u103 103),Z1406,Z1406⟩,⟨(R u60 Z2259 60),Z6046,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3068 60),(R Z7006 u35 35),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z724,Z4494,Z7706,Z724⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6318 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R (R Z7190 u80 80) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7384,(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z4938 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z5613 u100 100),Z1946,Z1946⟩,⟨Z2758,Z6726,Z2758,Z2758⟩⟩,⟨⟨(R u72 Z331 72),Z4086,(R Z7484 u80 80),(R u72 Z331 72)⟩,⟨(R u93 Z1293 93),(R Z5193 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,(R Z5772 u100 100),Z2157,Z2157⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6854 u35 35),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z565,(R Z4330 u100 100),(R Z7633 u88 88),Z565⟩,⟨(R u60 Z1429 60),(R Z5325 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6114,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3209 u125 125),Z7064,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z784,Z4535,(R Z7736 u35 35),Z784⟩,⟨(R u93 Z1591 93),(R Z5469 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z6386,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7222,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7420 u80 80),(R u65 Z126 65)⟩,⟨Z1117,Z4968,Z1117,Z1117⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨Z2780,Z6761,Z2780,Z2780⟩⟩,⟨⟨(R Z429 u13 13),(R Z4190 u20 20),(R Z7513 u35 35),(R Z429 u13 13)⟩,⟨Z1342,Z5224,Z1342,Z1342⟩,⟨Z2178,(R Z5828 u103 103),Z2178,Z2178⟩,⟨Z2990,(R Z6902 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z582,Z4374,(R (R Z7653 u35 35) u88 88),Z582⟩,⟨(R Z1465 u124 124),(R Z5364 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2337 45),Z6182,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R Z7095 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),(R Z4582 u100 100),Z7761,(R Z907 u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5511 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6462 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3543,Z7252,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7301 u80 80),(R u65 Z23 65)⟩,⟨(R Z959 u20 20),Z4655,Z7798,(R Z959 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5546 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2651 u20 20),Z6558,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R (R Z7444 u35 35) u80 80),(R u1 Z195 1)⟩,⟨Z1167,Z5000,Z1167,Z1167⟩,⟨Z2038,Z5703,Z2038,Z2038⟩,⟨Z2843,(R Z6794 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z500,Z4240,Z7552,Z500⟩,⟨Z1380,Z5266,Z1380,Z1380⟩,⟨(R u107 Z2235 107),(R Z5994 u35 35),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3056 60),(R (R Z6973 u35 35) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4442,(R Z7680 u88 88),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5410 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6262,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3413,Z7153,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,Z7357,(R u1 Z41 1)⟩,⟨Z1025,Z4922,Z7833,Z1025⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨Z2734,Z6634,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z286 72),Z4064,(R Z7463 u80 80),(R u72 Z286 72)⟩,⟨(R Z1223 u20 20),Z5025,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 (R u107 Z2110 107) 109),Z5733,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2859,(R Z6830 u35 35),Z2859,Z2859⟩⟩,⟨⟨(R Z537 u43 43),(R Z4286 u20 20),(R Z7597 u35 35),(R Z537 u43 43)⟩,⟨Z1410,Z5294,Z1410,Z1410⟩,⟨(R u107 Z2272 107),Z6062,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u60 Z3072 60),Z7012,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z747 u13 13),(R Z4515 u100 100),Z7712,(R Z747 u13 13)⟩,⟨Z1553,Z5450,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6334 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7194 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7399 u80 80) u88 88),Z88⟩,⟨(R u93 Z1083 93),(R Z4947 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z5621,Z1950,Z1950⟩,⟨Z2764,Z6741,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z380 72),Z4094,Z7493,(R u72 Z380 72)⟩,⟨Z1310,(R Z5203 u20 20),Z1310,Z1310⟩,⟨Z2161,(R Z5791 u103 103),Z2161,Z2161⟩,⟨(R u113 Z2927 113),Z6859,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,(R Z4338 u103 103),(R Z7638 u88 88),Z569⟩,⟨Z1442,(R (R Z5332 u20 20) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7071 u80 80),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z793 14),Z4540,Z7741,(R u14 Z793 14)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5477,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,(R Z7232 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R (R Z7425 u35 35) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z1141,Z4975,Z1141,Z1141⟩,⟨Z1973,Z5659,Z1973,Z1973⟩,⟨Z2784,Z6768,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z447 65),Z4196,Z7523,(R u65 Z447 65)⟩,⟨Z1347,Z5233,Z1347,Z1347⟩,⟨Z2182,Z5845,Z2182,Z2182⟩,⟨(R Z2994 u124 124),(R (R Z6934 u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z588,(R Z4382 u100 100),(R (R Z7657 u35 35) u88 88),Z588⟩,⟨(R u29 Z1477 29),(R Z5371 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6191,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R (R Z7109 u35 35) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4592 u103 103),(R Z7772 u35 35),Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5517,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6478 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3550,(R Z7259 u35 35),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨Z969,Z4667,Z7809,Z969⟩,⟨Z1829,Z5554,Z1829,Z1829⟩,⟨(R Z2676 u124 124),(R Z6578 u35 35),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7448 u80 80),(R u65 Z232 65)⟩,⟨Z1190,Z5005,Z1190,Z1190⟩,⟨Z2047,(R Z5712 u100 100),Z2047,Z2047⟩,⟨Z2847,Z6803,Z2847,Z2847⟩⟩,⟨⟨(R Z507 u78 78),(R Z4254 u20 20),Z7561,(R Z507 u78 78)⟩,⟨Z1384,(R Z5272 u100 100),Z1384,Z1384⟩,⟨(R (R u107 Z2240 107) u111 111),Z6010,(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨(R u60 Z3060 60),Z6982,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,Z7692,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5426,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z6294 u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨Z3432,(R Z7173 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7364 u35 35),(R u1 Z45 1)⟩,⟨Z1035,(R Z4927 u100 100),Z7844,Z1035⟩,⟨(R u109 Z1917 109),Z5601,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6662,Z2748,Z2748⟩⟩,⟨⟨Z300,Z4071,(R Z7469 u80 80),Z300⟩,⟨Z1254,(R Z5032 u103 103),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2122 107) 109),Z5745,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2869,Z6841,Z2869,Z2869⟩⟩,⟨⟨Z544,(R Z4298 u20 20),(R Z7602 u35 35),Z544⟩,⟨Z1414,Z5308,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6078,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7024,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z771 u80 80),Z4520,Z7721,(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5456 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z6354 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3469,(R Z7198 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R Z7406 u80 80),(R u1 Z99 1)⟩,⟨Z1098,(R Z4956 u100 100),Z1098,Z1098⟩,⟨Z1956,(R Z5628 u103 103),Z1956,Z1956⟩,⟨Z2771,(R Z6749 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4103,(R Z7502 u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨Z2166,Z5798,Z2166,Z2166⟩,⟨(R u60 Z2949 60),Z6874,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z573,Z4352,(R Z7644 u88 88),Z573⟩,⟨Z1450,(R Z5341 u20 20),Z1450,Z1450⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7078 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4555 u100 100),Z7745,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1623,(R Z5486 u103 103),Z1623,Z1623⟩,⟨(R u113 Z2550 113),Z6426,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,Z7241,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3818,(R (R Z7429 u80 80) u88 88),(R Z163 u8 8)⟩,⟨(R Z1145 u88 88),(R Z4981 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R Z5667 u100 100),Z1987,Z1987⟩,⟨Z2797,Z6773,Z2797,Z2797⟩⟩,⟨⟨(R u14 Z466 14),Z4206,(R Z7533 u35 35),(R u14 Z466 14)⟩,⟨Z1354,Z5242,Z1354,Z1354⟩,⟨Z2186,Z5915,Z2186,Z2186⟩,⟨(R Z2998 u124 124),(R Z6941 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z593,Z4403,(R Z7662 u88 88),Z593⟩,⟨(R u93 Z1485 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6202,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,(R Z7115 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z926,Z4604,(R Z7777 u35 35),Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5523,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6502,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3568,Z7267,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7280,(R u1 Z5 1)⟩,⟨Z932,(R Z4623 u103 103),(R Z7784 u35 35),Z932⟩,⟨Z1736,Z5533,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6538,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3830,(R (R Z7435 u35 35) u80 80),(R u72 Z172 72)⟩,⟨Z1151,Z4987,Z1151,Z1151⟩,⟨(R Z2003 u35 35),Z5678,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u127 Z2822 127),(R (R Z6784 u35 35) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4220,Z7540,(R u14 Z477 14)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨(R u107 Z2219 107),(R Z5970 u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z6951,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z601,Z4426,(R Z7668 u88 88),Z601⟩,⟨(R u93 Z1491 93),(R Z5388 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7335 u88 88),(R u65 Z32 65)⟩,⟨Z986,Z4702,Z7819,Z986⟩,⟨Z1834,Z5568,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6602,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3881,(R (R Z7455 u35 35) u80 80),(R u14 Z255 14)⟩,⟨(R Z1198 u88 88),(R Z5014 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2070,Z5720,Z2070,Z2070⟩,⟨Z2852,(R Z6821 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z512,(R Z4266 u20 20),(R Z7576 u88 88),Z512⟩,⟨Z1396,Z5280,Z1396,Z1396⟩,⟨(R u60 Z2256 60),Z6034,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7002 u35 35),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4471,(R Z7701 u35 35),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u93 Z1527 93),Z5438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6307 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z7183,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7374,(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z4933,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,(R (R Z5609 u100 100) u103 103),Z1940,Z1940⟩,⟨Z2755,Z6694,Z2755,Z2755⟩⟩,⟨⟨(R Z325 u8 8),Z4080,(R Z7477 u80 80),(R Z325 u8 8)⟩,⟨(R u93 Z1286 93),Z5047,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R (R Z5766 u100 100) u103 103),Z2151,Z2151⟩,⟨(R Z2889 u88 88),(R Z6850 u35 35),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4322,Z7618,(R u107 Z556 107)⟩,⟨(R u60 Z1423 60),(R Z5320 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2306 45),Z6102,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7055,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z780 14),Z4528,(R Z7733 u35 35),(R u14 Z780 14)⟩,⟨(R u93 Z1582 93),(R Z5464 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6374,Z2522,Z2522⟩,⟨Z3493,Z7210,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7416 u80 80),(R u65 Z117 65)⟩,⟨Z1111,Z4962,Z1111,Z1111⟩,⟨Z1963,Z5645,Z1963,Z1963⟩,⟨Z2776,Z6758,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4114,(R Z7508 u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1330,Z5217,Z1330,Z1330⟩,⟨Z2175,(R Z5818 u103 103),Z2175,Z2175⟩,⟨Z2978,Z6894,Z2978,Z2978⟩⟩,⟨⟨Z579,Z4364,(R Z7649 u88 88),Z579⟩,⟨(R Z1462 u124 124),(R Z5350 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2334 45),(R Z6174 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7088,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4572 u100 100),Z7754,(R Z904 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5501,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6450 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3539,(R Z7248 u35 35),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7297 u80 80),(R u65 Z20 65)⟩,⟨Z953,(R Z4643 u103 103),(R Z7789 u35 35),Z953⟩,⟨(R Z1759 u100 100),Z5540,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2617 113),Z6547,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z181,Z3858,(R Z7439 u80 80),Z181⟩,⟨Z1158,Z4995,Z1158,Z1158⟩,⟨Z2033,Z5691,Z2033,Z2033⟩,⟨Z2840,(R Z6788 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z489,Z4235,Z7544,Z489⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨(R u107 Z2229 107),(R Z5983 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6968,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4434,(R Z7674 u88 88),(R Z612 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5398 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u64 Z2454 64),(R Z6246 u88 88),(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3382,(R Z7143 u35 35),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R Z7353 u35 35),(R u1 Z37 1)⟩,⟨Z1019,Z4715,Z7824,Z1019⟩,⟨Z1838,Z5587,Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z6618,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4060 u20 20),(R (R Z7459 u35 35) u80 80),(R u72 Z276 72)⟩,⟨Z1210,(R Z5021 u103 103),Z1210,Z1210⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5727 u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2856,(R Z6825 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z533,(R (R Z4276 u20 20) u100 100),(R Z7588 u35 35),Z533⟩,⟨Z1407,(R Z5287 u103 103),Z1407,Z1407⟩,⟨(R u60 Z2261 60),Z6050,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7007 u35 35),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z729,Z4495,Z7707,Z729⟩,⟨(R u93 Z1533 93),(R Z5444 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6323 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R Z7191 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7385,(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4939 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,(R Z5615 u100 100),Z1947,Z1947⟩,⟨Z2760,Z6734,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z332 72),Z4087,(R Z7486 u80 80),(R u72 Z332 72)⟩,⟨Z1304,(R Z5194 u20 20),Z1304,Z1304⟩,⟨Z2158,(R Z5779 u100 100),Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z6856,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z566,(R Z4332 u100 100),(R (R Z7634 u35 35) u88 88),Z566⟩,⟨(R u60 Z1432 60),(R Z5329 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3255 127),(R Z7068 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z787,Z4536,(R Z7737 u35 35),Z787⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5471 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7224,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7421 u80 80),(R u65 Z127 65)⟩,⟨Z1119,Z4970,Z1119,Z1119⟩,⟨Z1969,(R Z5655 u103 103),Z1969,Z1969⟩,⟨Z2781,(R Z6764 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),(R Z4192 u20 20),Z7514,(R u65 Z434 65)⟩,⟨Z1344,(R Z5225 u100 100),Z1344,Z1344⟩,⟨Z2179,(R Z5830 u103 103),Z2179,Z2179⟩,⟨Z2991,Z6907,Z2991,Z2991⟩⟩,⟨⟨Z583,Z4378,(R (R Z7654 u35 35) u88 88),Z583⟩,⟨(R u29 Z1469 29),(R Z5366 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6186 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3320,Z7100,Z3320,Z3320⟩⟩,⟨⟨Z908,(R Z4583 u100 100),(R Z7769 u35 35),Z908⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5512,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2574,(R Z6466 u88 88),Z2574,Z2574⟩,⟨Z3545,Z7254,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7302 u80 80),(R u65 Z24 65)⟩,⟨(R Z960 u20 20),Z4656,Z7803,(R Z960 u20 20)⟩,⟨Z1763,(R Z5547 u100 100),Z1763,Z1763⟩,⟨Z2661,Z6562,Z2661,Z2661⟩⟩,⟨⟨(R Z218 u13 13),Z3868,(R Z7445 u80 80),(R Z218 u13 13)⟩,⟨Z1169,(R Z5002 u100 100),Z1169,Z1169⟩,⟨Z2041,(R Z5708 u100 100),Z2041,Z2041⟩,⟨Z2844,(R Z6797 u35 35),Z2844,Z2844⟩⟩,⟨⟨Z501,Z4246,Z7554,Z501⟩,⟨Z1381,(R Z5268 u100 100),Z1381,Z1381⟩,⟨(R (R u107 Z2236 107) u111 111),Z5998,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6974 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4443,(R Z7683 u88 88),(R Z617 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5413 u20 20),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6270,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3417,Z7158,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z7359,(R u1 Z42 1)⟩,⟨Z1029,Z4923,Z7835,Z1029⟩,⟨(R u45 Z1873 45),(R Z5598 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2738,Z6638,Z2738,Z2738⟩⟩,⟨⟨(R u72 Z289 72),Z4066,(R Z7465 u80 80),(R u72 Z289 72)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5027,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z5734,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2860 64),Z6832,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z539,(R Z4294 u20 20),(R Z7598 u35 35),Z539⟩,⟨Z1411,Z5296,Z1411,Z1411⟩,⟨(R u107 Z2275 107),(R Z6066 u35 35),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 Z3076 60),Z7016,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z748 u13 13),(R Z4516 u100 100),Z7715,(R Z748 u13 13)⟩,⟨(R u29 Z1554 29),Z5452,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6338 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R Z7195 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R (R Z7402 u35 35) u80 80),(R u1 Z89 1)⟩,⟨Z1091,(R Z4948 u20 20),Z1091,Z1091⟩,⟨Z1951,Z5623,Z1951,Z1951⟩,⟨Z2768,Z6743,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z383 72),Z4095,Z7496,(R u72 Z383 72)⟩,⟨Z1315,(R Z5204 u20 20),Z1315,Z1315⟩,⟨Z2162,(R Z5792 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2934 113),Z6863,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z570,(R Z4340 u103 103),(R Z7639 u88 88),Z570⟩,⟨Z1444,(R Z5335 u20 20),Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R Z6134 u35 35),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z7073 u35 35) u80 80),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z802 u8 8),Z4546,Z7742,(R Z802 u8 8)⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z6414 u35 35),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R Z7233 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3811,(R (R Z7426 u80 80) u88 88),Z139⟩,⟨(R Z1142 u88 88),Z4977,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1974,Z5661,Z1974,Z1974⟩,⟨Z2785,Z6769,Z2785,Z2785⟩⟩,⟨⟨Z455,Z4198,Z7525,Z455⟩,⟨Z1348,Z5236,Z1348,Z1348⟩,⟨Z2183,Z5848,Z2183,Z2183⟩,⟨(R Z2995 u124 124),(R Z6936 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z589,Z4388,(R (R Z7658 u35 35) u88 88),Z589⟩,⟨(R u29 Z1479 29),(R (R Z5373 u20 20) u100 100),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R Z7110 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z923,Z4595,(R Z7773 u35 35),Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6482 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3563,(R Z7260 u35 35),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7312,(R u65 Z28 65)⟩,⟨Z971,Z4668,Z7810,Z971⟩,⟨Z1830,Z5555,Z1830,Z1830⟩,⟨(R Z2677 u100 100),(R Z6582 u35 35),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7450 u80 80),(R u65 Z233 65)⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨(R Z2053 u8 8),(R Z5713 u100 100),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2848 64),(R Z6806 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4256 u20 20),(R Z7568 u88 88),(R Z508 u78 78)⟩,⟨Z1385,(R Z5273 u100 100),Z1385,Z1385⟩,⟨(R (R u107 Z2241 107) u111 111),Z6014,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u60 Z3061 60),Z6984,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z682 14),Z4454,(R Z7697 u35 35),(R u14 Z682 14)⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R Z6298 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z7177,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z7365 u35 35),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z4928,Z7846,(R Z1036 u88 88)⟩,⟨(R Z1920 u103 103),Z5603,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6674,Z2749,Z2749⟩⟩,⟨⟨Z314,Z4074,(R Z7471 u80 80),Z314⟩,⟨(R u29 Z1255 29),(R Z5034 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z545 107),(R Z4306 u20 20),(R Z7603 u35 35),(R u107 Z545 107)⟩,⟨Z1416,(R Z5313 u20 20),Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,Z7028,Z3158,Z3158⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4523 u103 103),Z7723,(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1565 29),Z5457,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3471,(R Z7199 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R Z7408 u80 80),(R u1 Z100 1)⟩,⟨Z1101,Z4957,Z1101,Z1101⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨Z2772,(R Z6752 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4104,(R (R Z7503 u35 35) u88 88),(R (R u72 Z401 72) u80 80)⟩,⟨Z1323,Z5211,Z1323,Z1323⟩,⟨Z2170,Z5800,Z2170,Z2170⟩,⟨(R u60 Z2958 60),Z6875,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z574,Z4354,(R Z7645 u88 88),Z574⟩,⟨Z1451,(R (R Z5342 u20 20) u100 100),Z1451,Z1451⟩,⟨(R u45 Z2330 45),Z6150,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7080 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4556 u100 100),Z7748,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1624 64),Z5489,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2551 113),Z6430,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3533,Z7242,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3821,(R (R Z7430 u80 80) u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1146,Z4982,Z1146,Z1146⟩,⟨(R Z1998 u35 35),(R Z5668 u100 100),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2809 u63 63),Z6774,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u14 Z471 14),Z4210,(R Z7534 u35 35),(R u14 Z471 14)⟩,⟨Z1355,Z5243,Z1355,Z1355⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨Z2999,(R Z6944 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z594,Z4404,(R Z7663 u88 88),Z594⟩,⟨(R u93 Z1486 93),(R (R Z5378 u20 20) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u78 78),Z6206,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3352,(R Z7116 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z927,Z4607,(R Z7778 u35 35),Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6511,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3569,Z7269,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7284,(R u1 Z12 1)⟩,⟨Z933,(R Z4631 u103 103),(R Z7785 u35 35),Z933⟩,⟨Z1737,Z5535,Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6542,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3835,(R Z7436 u80 80),(R u72 Z173 72)⟩,⟨Z1152,Z4989,Z1152,Z1152⟩,⟨Z2030,(R Z5682 u103 103),Z2030,Z2030⟩,⟨(R u127 Z2828 127),(R Z6785 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4224 u103 103),Z7541,(R u14 Z478 14)⟩,⟨Z1360,(R Z5258 u100 100),Z1360,Z1360⟩,⟨(R u107 Z2223 107),Z5974,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u127 Z3043 127),Z6954,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z605,Z4427,(R Z7669 u88 88),Z605⟩,⟨(R u93 Z1493 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 Z2445 64),(R Z6234 u80 80),(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3363,(R Z7138 u35 35),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7336 u88 88),(R u65 Z34 65)⟩,⟨Z988,Z4703,Z7820,Z988⟩,⟨Z1835,Z5577,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6606,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4054,(R (R Z7456 u35 35) u80 80),(R u14 Z264 14)⟩,⟨(R Z1199 u88 88),(R Z5016 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u72 Z2071 72),Z5721,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2853,(R Z6822 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z518,(R Z4268 u20 20),(R Z7579 u35 35),Z518⟩,⟨Z1400,Z5281,Z1400,Z1400⟩,⟨Z2257,Z6038,Z2257,Z2257⟩,⟨(R u60 Z3066 60),(R Z7003 u35 35),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),(R Z4484 u103 103),(R Z7702 u35 35),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u93 Z1528 93),Z5439,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6310 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7188 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z7378,(R u65 Z67 65)⟩,⟨Z1042,Z4935,Z1042,Z1042⟩,⟨Z1943,(R Z5610 u100 100),Z1943,Z1943⟩,⟨Z2756,(R Z6719 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z328 72),(R Z4082 u100 100),(R Z7480 u80 80),(R u72 Z328 72)⟩,⟨(R u93 Z1287 93),Z5049,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R Z5769 u100 100),Z2152,Z2152⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6851 u35 35),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4326,Z7624,(R u107 Z557 107)⟩,⟨Z1425,(R Z5322 u20 20),Z1425,Z1425⟩,⟨(R u45 Z2307 45),Z6106,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7061,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z781 14),Z4533,(R Z7734 u35 35),(R u14 Z781 14)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5466 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z7212,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7418 u80 80),(R u65 Z118 65)⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨Z1965,Z5648,Z1965,Z1965⟩,⟨Z2777,Z6759,Z2777,Z2777⟩⟩,⟨⟨Z406,Z4115,(R Z7509 u88 88),Z406⟩,⟨Z1335,Z5218,Z1335,Z1335⟩,⟨Z2176,(R Z5819 u103 103),Z2176,Z2176⟩,⟨Z2979,Z6895,Z2979,Z2979⟩⟩,⟨⟨Z580,Z4370,(R Z7650 u88 88),Z580⟩,⟨(R Z1463 u124 124),(R Z5352 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2335 45),Z6178,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7091,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4575 u100 100),Z7759,(R Z905 u20 20)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5504,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6454 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,Z7250,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7298 u35 35) u80 80),(R u65 Z21 65)⟩,⟨Z954,(R Z4644 u103 103),(R Z7794 u35 35),Z954⟩,⟨(R Z1760 u100 100),(R Z5542 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z184 72),Z3859,(R Z7440 u80 80),(R u72 Z184 72)⟩,⟨Z1160,Z4997,Z1160,Z1160⟩,⟨Z2035,Z5698,Z2035,Z2035⟩,⟨Z2841,(R Z6790 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z495,Z4236,Z7547,Z495⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨(R u107 Z2230 107),Z5986,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 Z3054 60),(R Z6971 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4438 u103 103),(R Z7676 u88 88),(R Z613 u80 80)⟩,⟨Z1500,(R Z5399 u20 20),Z1500,Z1500⟩,⟨Z2457,Z6254,Z2457,Z2457⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,Z7354,(R u1 Z38 1)⟩,⟨Z1023,Z4716,Z7825,Z1023⟩,⟨(R Z1839 u35 35),(R Z5588 u100 100),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2726 113),Z6622,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4062,(R Z7461 u80 80),(R u72 Z277 72)⟩,⟨Z1216,Z5022,Z1216,Z1216⟩,⟨Z2083,(R Z5728 u103 103),Z2083,Z2083⟩,⟨(R u64 Z2857 64),(R Z6826 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z534 u43 43),(R Z4278 u20 20),Z7589,(R Z534 u43 43)⟩,⟨Z1408,(R Z5290 u103 103),Z1408,Z1408⟩,⟨(R u60 Z2262 60),(R Z6054 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7009,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z745 u13 13),Z4496,Z7708,(R Z745 u13 13)⟩,⟨(R u93 Z1535 93),Z5445,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6326 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7192 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,Z7389,(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z4940 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5618,Z1948,Z1948⟩,⟨Z2762,Z6735,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z334 72),Z4088,(R Z7489 u88 88),(R u72 Z334 72)⟩,⟨Z1307,(R Z5197 u20 20),Z1307,Z1307⟩,⟨Z2159,(R Z5781 u100 100),Z2159,Z2159⟩,⟨Z2916,Z6857,Z2916,Z2916⟩⟩,⟨⟨Z567,Z4334,(R Z7635 u88 88),Z567⟩,⟨Z1440,(R (R Z5330 u20 20) u100 100),Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z6122 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7069 u80 80),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z789 14),Z4538,(R Z7738 u35 35),(R u14 Z789 14)⟩,⟨(R u93 Z1593 93),Z5474,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,(R Z7227 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R (R Z7423 u80 80) u88 88),(R u65 Z128 65)⟩,⟨Z1120,Z4972,Z1120,Z1120⟩,⟨Z1971,Z5656,Z1971,Z1971⟩,⟨Z2782,Z6765,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z441 65),Z4194,Z7517,(R u65 Z441 65)⟩,⟨Z1345,Z5230,Z1345,Z1345⟩,⟨Z2180,(R Z5833 u103 103),Z2180,Z2180⟩,⟨Z2992,Z6912,Z2992,Z2992⟩⟩,⟨⟨Z584,Z4379,(R (R Z7655 u35 35) u88 88),Z584⟩,⟨(R u29 Z1470 29),(R Z5368 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6187 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩,⟨⟨Z920,(R Z4584 u100 100),(R Z7770 u35 35),Z920⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5514,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2575,(R Z6470 u88 88),Z2575,Z2575⟩,⟨Z3546,(R Z7257 u35 35),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7304 u80 80),(R u65 Z25 65)⟩,⟨Z967,Z4659,Z7804,Z967⟩,⟨(R u107 Z1811 107),(R Z5549 u100 100),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2667,(R Z6570 u35 35),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R Z7446 u80 80),(R u65 Z221 65)⟩,⟨Z1172,Z5003,Z1172,Z1172⟩,⟨Z2042,(R (R Z5709 u100 100) u103 103),Z2042,Z2042⟩,⟨(R u64 Z2845 64),Z6798,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z505,Z4247,Z7558,Z505⟩,⟨Z1382,(R (R Z5269 u100 100) u103 103),Z1382,Z1382⟩,⟨(R (R u107 Z2237 107) u111 111),Z6002,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6978 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,(R Z7688 u35 35),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5421 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z6274,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨Z3422,Z7165,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z7362 u35 35),(R u1 Z43 1)⟩,⟨Z1030,Z4924,Z7840,Z1030⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z6654,Z2743,Z2743⟩⟩,⟨⟨Z292,Z4068,(R Z7466 u80 80),Z292⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5029 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),Z5736,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2863,(R Z6839 u35 35),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z542 107),(R Z4295 u20 20),(R Z7599 u35 35),(R u107 Z542 107)⟩,⟨Z1412,Z5303,Z1412,Z1412⟩,⟨Z2281,Z6070,Z2281,Z2281⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7017,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z750 u13 13),Z4518,Z7716,(R Z750 u13 13)⟩,⟨(R u29 Z1555 29),(R Z5454 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6342 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7196 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,(R Z7403 u80 80),(R u1 Z90 1)⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨Z1953,(R Z5625 u103 103),Z1953,Z1953⟩,⟨Z2769,Z6745,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z386 72),Z4096,Z7498,(R u72 Z386 72)⟩,⟨Z1316,(R Z5206 u20 20),Z1316,Z1316⟩,⟨Z2164,(R Z5794 u103 103),Z2164,Z2164⟩,⟨(R Z2942 u125 125),Z6864,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z571,Z4350,(R Z7640 u88 88),Z571⟩,⟨Z1445,(R Z5336 u20 20),Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z6138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7075 u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4547,Z7743,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1615 64),(R Z5483 u103 103),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3527,(R Z7235 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R (R Z7427 u80 80) u88 88),Z141⟩,⟨(R Z1143 u88 88),Z4979,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,(R Z5663 u100 100),Z1975,Z1975⟩,⟨Z2786,Z6771,Z2786,Z2786⟩⟩,⟨⟨Z459,Z4200,(R Z7531 u35 35),Z459⟩,⟨Z1349,(R Z5237 u100 100),Z1349,Z1349⟩,⟨Z2184,Z5864,Z2184,Z2184⟩,⟨(R Z2996 u124 124),(R (R Z6937 u35 35) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z590,Z4395,(R Z7660 u88 88),Z590⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2360 109),Z6195,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R Z7111 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z924,Z4602,(R Z7774 u35 35),Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5521,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z6494,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3564,(R Z7263 u35 35),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7320 u88 88),(R u65 Z29 65)⟩,⟨Z979,Z4694,Z7812,Z979⟩,⟨Z1831,Z5557,Z1831,Z1831⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6586 u35 35),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R Z7451 u80 80),(R u65 Z239 65)⟩,⟨(R Z1195 u88 88),Z5008,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2054 u8 8),(R Z5715 u100 100),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u64 Z2849 64),Z6813,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z509,(R Z4258 u20 20),(R (R Z7569 u35 35) u88 88),Z509⟩,⟨Z1391,(R Z5275 u100 100),Z1391,Z1391⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨(R u60 Z3062 60),Z6986,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u14 Z684 14),Z4455,(R Z7698 u35 35),(R u14 Z684 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5433 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2491 49),(R (R Z6302 u80 80) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R Z7179 u35 35),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7368 u35 35),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),(R Z4929 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2750,Z6678,Z2750,Z2750⟩⟩,⟨⟨Z320,Z4077,(R Z7472 u80 80),Z320⟩,⟨(R u29 Z1266 29),Z5037,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2145,(R Z5754 u100 100),Z2145,Z2145⟩,⟨Z2878,Z6843,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z547 107),Z4314,Z7606,(R u107 Z547 107)⟩,⟨(R u60 Z1417 60),(R Z5316 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3169 64),Z7029,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4524 u103 103),Z7725,(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1567 29),Z5459,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R Z7200 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7409 u80 80),(R u1 Z102 1)⟩,⟨Z1105,(R Z4958 u103 103),Z1105,Z1105⟩,⟨Z1960,Z5634,Z1960,Z1960⟩,⟨Z2773,Z6753,Z2773,Z2773⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4106,(R Z7504 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1327,(R Z5212 u100 100),Z1327,Z1327⟩,⟨Z2171,Z5807,Z2171,Z2171⟩,⟨(R u60 Z2959 60),Z6876,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z576,Z4356,(R Z7646 u88 88),Z576⟩,⟨Z1453,(R Z5345 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3279 64),Z7082,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4558 u100 100) u103 103),Z7749,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1625 64),Z5490,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2552 113),Z6434,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3534,Z7243,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R (R Z7431 u80 80) u88 88),(R Z165 u20 20)⟩,⟨(R Z1147 u88 88),(R Z4983 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1999 u35 35),(R Z5670 u100 100),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2810,(R Z6779 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u14 Z472 14),Z4211,(R Z7536 u35 35),(R u14 Z472 14)⟩,⟨Z1356,Z5245,Z1356,Z1356⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,⟨(R u60 Z3003 60),(R Z6947 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z595,Z4408,(R Z7664 u88 88),Z595⟩,⟨(R u93 Z1487 93),(R (R Z5380 u20 20) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z6210,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3353,(R Z7119 u35 35),Z3353,Z3353⟩⟩,⟨⟨Z928,Z4608,(R Z7779 u35 35),Z928⟩,⟨Z1712,Z5527,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6514,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3570,Z7273,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35626 ok35626)
