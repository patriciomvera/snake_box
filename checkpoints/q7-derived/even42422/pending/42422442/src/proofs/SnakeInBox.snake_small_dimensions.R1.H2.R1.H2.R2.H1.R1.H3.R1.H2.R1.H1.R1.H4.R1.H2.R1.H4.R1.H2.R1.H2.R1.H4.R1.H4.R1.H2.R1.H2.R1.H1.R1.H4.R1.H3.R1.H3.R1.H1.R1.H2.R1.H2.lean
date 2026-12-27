import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 9076734911060837531662) (lf 57349)) (node (lf 303139) (lf 1144021519279570988) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 963870387090407478) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 882796796832153638) (lf 843877) (lf 843877))) (node (node (lf 9740205143286557491204) (lf 3522881) (lf 828744803398647830) (lf 9740205143286557491204)) (node (lf 7181000715) (lf 756690508969115664) (lf 7181000715) (lf 7181000715)) (node (lf 57730333745221) (lf 864790089333997620) (lf 57730333745221) (lf 57730333745221)) (node (lf 197919140266056) (lf 1130531063778312272) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1187857) (lf 3178869) (lf 1062950674377408560) (lf 1187857)) (node (lf 1369129474381414416) (lf 11274879000) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5839167571) (lf 882790748243132424) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395719213236274) (lf 8781316786604770230280) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447000599) (lf 112163272884248) (lf 9076843033735778336848) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 783718704608559132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 1071941932995690510) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056315) (lf 738667307924226060) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 3195173) (lf 675621316556144660) (lf 1335435)) (node (lf 99517145063557) (lf 1135006073083625524) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 1144026466813460556) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 107762541953072) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 1071939183277096982) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 864783497096069136) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 7896161326730020814902) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 118757658722392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 3416479) (lf 1108004263508508720) (lf 5435957257)) (node (lf 64325255864357) (lf 95662343831576) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 85221279006728) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576213) (lf 9002758780282980319240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910025) (lf 783715955829489692) (lf 9076897090125446414440) (lf 1677910025)) (node (lf 106115288719541) (lf 8264916049926136627228) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 972862741596012564) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 76974404272140) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 7969876226739257507860) (lf 9463472261)) (node (lf 100617059377319) (lf 1135012670153392192) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 7896026213243641315372) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 16845373488) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3277145) (lf 8781587017975575740452) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 7084360451406527102992) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 8265105220901695832128) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 1130538762238869612) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 8560262128882793775160) (lf 14161191059)) (node (lf 103915996881045) (lf 963870381587218456) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 1130511268005314572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798732086116386390102) (lf 8707745983091911983112) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1286299) (lf 95668787241006) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 9298023790048298139676) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1130504671606538262) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 9076842996352382992396) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122887) (lf 3424567) (lf 9076861015148939018260) (lf 122887)) (node (lf 101716168335497) (lf 1135030264486920288) (lf 101716168335497) (lf 101716168335497)) (node (lf 843849) (lf 9298167914032467279916) (lf 843849) (lf 843849)) (node (lf 7449927719) (lf 972885282054144068) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 9076680881059448520742) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 92369445945368) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262754050588686) (lf 129752774959212) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 17114718383) (lf 9002641686692668473352) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 1144003925214478352) (lf 8781623064364780814404) (lf 99516339626131)) (node (lf 65424633258007) (lf 139646433034264) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568621101266) (lf 698140415144149006) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577896681) (lf 1044909888931430408) (lf 16577896681) (lf 16577896681))) (node (node (lf 237585) (lf 138551552704636) (lf 237585) (lf 237585)) (node (lf 8389140541) (lf 1135001675372658732) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 972855593428254734) (lf 155659)) (node (lf 1368227) (lf 107214061240366) (lf 1368227) (lf 1368227)) (node (lf 532543) (lf 954868685393788992) (lf 532543) (lf 532543)) (node (lf 843811) (lf 1130522264866586662) (lf 843811) (lf 843811))) (node (node (lf 92918464454789) (lf 3227973) (lf 8707745990788493377558) (lf 92918464454789)) (node (lf 11745452171) (lf 6715317483540607893520) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 918833285130944564) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257833) (lf 1098992668690514000) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973577) (lf 3342709) (lf 1044942872669356080) (lf 1140973577)) (node (lf 12282405043) (lf 123156577386520) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 972862740790706184) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 675614714117668872) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 117660831105048) (lf 9076897076931306881104) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 918826693429919772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 698140415546802196) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072827) (lf 8560027917512914272268) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 972858889278455828) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1008906383028650038) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543153) (lf 1144037461929738336) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 118757658394672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3539279) (lf 936838887815643172) (lf 42333143932939)) (node (lf 90673421238059478307651596) (lf 1008898685172187152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 9371954895824997842998) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 1130534363923857512) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697059465) (lf 3539325) (lf 127551939608624) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 1144009971319816216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 698139315498287116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549813) (lf 972852292208689160) (lf 16980549813) (lf 16980549813))) (node (node (lf 48929945346057) (lf 878307490923020316) (lf 1099008060041363564) (lf 48929945346057)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 8560172032700990390284) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 127005875314855) (lf 112163272884296) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565911115726917) (lf 7822284272944942678060) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3440987) (lf 8560262117887677497380) (lf 86321394720901)) (node (lf 34637904994343) (lf 864770298124697616) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 963886874261880904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1130538762373087342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944596496403) (lf 878296495001272336) (lf 9076843020541638803512) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 105557948629016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1044920335097200652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 882780302345797640) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329101) (lf 100066833752118) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 1134992876326420508) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130517865746268182) (lf 15101305045) (lf 15101305045)) (node (lf 70926889394241) (lf 6051198666989325418510) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 7969732112650693017622) (lf 9597689991)) (node (lf 128105521160357) (lf 702640708586242064) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286981) (lf 819750794525327406) (lf 5973286981) (lf 5973286981)) (node (lf 16040927463) (lf 1062957274601717828) (lf 16040927463) (lf 16040927463))) (node (node (lf 139279) (lf 3309929) (lf 8560262118987189125158) (lf 139279)) (node (lf 1071961176664260774) (lf 864776894657298456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 1130481580922486792) (lf 5436448785) (lf 5436448785)) (node (lf 16040960233) (lf 7231763262812585050120) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136348821) (lf 11275624472) (lf 8707908145663846449220) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 1135019264605519896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568621101206) (lf 1130494775464869902) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577798329) (lf 1098953084459974664) (lf 16577798329) (lf 16577798329))) (node (node (lf 532505) (lf 878297596391964716) (lf 532505) (lf 532505)) (node (lf 4094009373) (lf 963865989043896366) (lf 4094009373) (lf 4094009373)) (node (lf 6510288977) (lf 936838892849070116) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 9002749776382260445198) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 675621311187435540) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1135002774548742190) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516143) (lf 112161460944968) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349))) (node (node (lf 92368641532038) (lf 3162439) (lf 9002947939163911618582) (lf 92368641532038)) (node (lf 26941055131685) (lf 7822122127965194256400) (lf 26941055131685) (lf 26941055131685)) (node (lf 630859) (lf 7896161325630509187124) (lf 630859) (lf 630859)) (node (lf 1908905) (lf 114359612211280) (lf 1908905) (lf 1908905))) (node (node (lf 5435957263) (lf 3277175) (lf 107760730013744) (lf 5435957263)) (node (lf 16308953267) (lf 864785690750451736) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1062934733338279944) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300533) (lf 8559964864919107715080) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117659959222418) (lf 138549404860440) (lf 9076843038133824847960) (lf 117659959222418)) (node (lf 31339772813337) (lf 6420241642551826022428) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687700) (lf 1130494775867523092) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 8560036924712169029644) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 81372450783252) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 918841539252813888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241712) (lf 7527055302971760164908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 129752774836272) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3391829) (lf 7674728330355460833316) (lf 42334217707533)) (node (lf 103915460010125) (lf 774698305577123856) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 1008911876090298432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 1130538761970434152) (lf 15906726093) (lf 15906726093))) (node (node (lf 936828446616682632) (lf 3441023) (lf 7969876246530466807864) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 918833285130780696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 738675560435449868) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 7674674271766769500168) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972893717) (lf 954852741669879836) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 8264952078723155656732) (lf 12416622761) (lf 12416622761)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395)) (node (lf 70927023792239) (lf 8707800028486463782924) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13221666949) (lf 3326257) (lf 9002947938064399990804) (lf 13221666949)) (node (lf 127005875298439) (lf 963882481382768716) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940565911115702276) (lf 918828887084433452) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479126669) (lf 3318163) (lf 8707908128071660404772) (lf 112710479126669)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1135030259721961544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 138005219115126) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 819744752043212816) (lf 1098979472739041336) (lf 29139004497941)) (node (lf 1499191) (lf 1008911876090232856) (lf 1499191) (lf 1499191)) (node (lf 5973401623) (lf 1130534357749841932) (lf 5973401623) (lf 5973401623)) (node (lf 17114783927) (lf 936823497874341896) (lf 17114783927) (lf 17114783927))) (node (node (lf 846763051944411276) (lf 11275624520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 8265096193911231774748) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 7969669057857863204878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 828744798566744086) (lf 11208351879)) (node (lf 1044936279962468516) (lf 810727101253746704) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047094345) (lf 8265006131814288850990) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 3244397) (lf 8707908129171172032550) (lf 96216999387275)) (node (lf 35737416622125) (lf 1008892084880637976) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 1130485978969063432) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 6051198663690790535176) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 954862087049461892) (lf 95668450738200) (lf 9076861041537218084932) (lf 954862087049461892)) (node (lf 105015777091751) (lf 1144030862041055256) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 882790748645785614) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443449529) (lf 5534689831825006821388) (lf 16443449529) (lf 16443449529))) (node (node (lf 794689) (lf 94568939323436) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 98967321378868) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179345) (lf 1062939682415673380) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 747675612059320334) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 7969669061156398088212) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 864790095440904244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 139649252048968) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3342663) (lf 972859991474765846) (lf 9597722763)) (node (lf 33538393350181) (lf 774711504548495376) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1062968269717995608) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473613) (lf 3187075) (lf 114357799878704) (lf 3288473613)) (node (lf 29140480991253) (lf 1008900880973791256) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1098963530357309448) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724904574675183108148) (lf 7674584199774221926408) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910037) (lf 92369916755996) (lf 1071975467160813656) (lf 1677910037)) (node (lf 1405158271937331252) (lf 774704902646890524) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419804) (lf 936825693676109836) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 8560117993903508357140) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 963877535526600768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953567420) (lf 7527082324569524437036) (lf 12953567420) (lf 12953567420)) (node (lf 7315693605) (lf 138005084799024) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 882795695508586532) (lf 81000833945388945089052676)) (node (lf 1062952877763674276) (lf 7084333429808762830864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 1099008061853302892) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 3244417) (lf 882806690624864312) (lf 1204243)) (node (lf 103916265447589) (lf 864791188308672536) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 137998104920076) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975260727) (lf 828737106817253384) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3825410057) (lf 1134996726765027356) (lf 3825410057) (lf 3825410057)) (node (lf 417835) (lf 7527136358968959959068) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 747682760361295894) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443678942) (lf 9076770938758344933388) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543577607) (lf 3473717) (lf 9076770943156391444500) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1008922875703066708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 7822338316140471222316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 101165472677944) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 91268055433254) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 1008885487811231760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 663567) (lf 9298167936022699835476) (lf 663567) (lf 663567)) (node (lf 17114718443) (lf 7231754255613330292744) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237074) (lf 918841536031588368) (lf 9076734940747651481668) (lf 83418980840616371656237074)) (node (lf 31339772698647) (lf 116553870278680) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 85221547442188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204310421687) (lf 9002983960264349253640) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414155484147122316) (lf 117660831776854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 94569274867756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1130537656955863062) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 6125057700878335901710) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3244349) (lf 1071939182068629526) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 963849490866044944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028745) (lf 9298167915131978907694) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 138001863671876) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783705509597364358) (lf 3162479) (lf 882806686598234160) (lf 783705509597364358)) (node (lf 11215908654132681342992) (lf 95668786282520) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432081) (lf 85221278351368) (lf 14027432081) (lf 14027432081)) (node (lf 15973810384) (lf 7674512142180183867400) (lf 15973810384) (lf 15973810384))) (node (node (lf 1677910035) (lf 107215269134360) (lf 1107993269063565380) (lf 1677910035)) (node (lf 135802102669463) (lf 1135030259721961496) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 972862741193359374) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306548920) (lf 7969660049559096819724) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 4362313745) (lf 1008900885470511148) (lf 4362313745) (lf 4362313745)) (node (lf 12685058221) (lf 1008905283852566580) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095064) (lf 137999716188196) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195149) (lf 8560172033800502018062) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8560262105793049591822) (lf 155653)) (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 1008906383364194358) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1130511269750145062) (lf 942181) (lf 942181))) (node (node (lf 9740205143287027277830) (lf 3547567) (lf 7674728322658879438870) (lf 9740205143287027277830)) (node (lf 11745468587) (lf 6346382602065745772560) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 7822284277342989189172) (lf 48933166948361) (lf 48933166948361)) (node (lf 197919140249672) (lf 1062963871671484496) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9346855575561) (lf 3195253) (lf 101163660148784) (lf 9346855575561)) (node (lf 3691421747) (lf 112161460944920) (lf 3691421747) (lf 3691421747)) (node (lf 12470512451469814947858) (lf 1130511267736879112) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577896691) (lf 9002677715489687502856) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 116559171977240) (lf 1044949471350030416) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 810740302372831260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 1130534357884059662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1024123) (lf 7231862344203410636812) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3227941) (lf 7674584206371291693076) (lf 1597579)) (node (lf 125906229469349) (lf 100066497462326) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287656622) (lf 1008922876038611028) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925315) (lf 138001863180336) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3490125) (lf 9076897045045469675542) (lf 1155085)) (node (lf 59927477723173) (lf 92368640999440) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 138003205849176) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 3441021) (lf 118755846455344) (lf 44533509398537)) (node (lf 64325255864341) (lf 963865983540641816) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 137997837139976) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 828737101985349640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410071) (lf 878297595318222876) (lf 1108013060272865384) (lf 3825410071)) (node (lf 101717107974313) (lf 9297933718055750565916) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 1044920335634071572) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 8560117989505461846028) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 8560172037099036901396) (lf 10000343173)) (node (lf 96218610196615) (lf 1135014321366990912) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 882806692436803640) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3342681) (lf 9002947946860493013028) (lf 112709673787531)) (node (lf 1433647) (lf 7822230214356251344912) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9298122889031309770816) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 138004548026476) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 878287698908119056) (lf 9076770962947600744504) (lf 14161207443)) (node (lf 134702322458773) (lf 1008906378532012056) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 936833944040112140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13798732086116386390070) (lf 8781532959386884407304) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269907) (lf 107214062026798) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 918820090991411228) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 882790749182656534) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841377) (lf 1044912087954685964) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 1098959681529741332) (lf 2617434119)) (node (lf 128105521160359) (lf 1144037461594194016) (lf 128105521160359) (lf 128105521160359)) (node (lf 598023) (lf 9371954890327439704108) (lf 598023) (lf 598023)) (node (lf 974951) (lf 1130522266879852612) (lf 974951) (lf 974951))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 882796795020214310) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 774704900767711256) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 130852286586990) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 9076428662987640897544) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 1144021517400522768) (lf 9002983993249698086980) (lf 117108525670547)) (node (lf 34638307581975) (lf 954875276826345496) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 1130485979371716622) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577896665) (lf 9076861008551869251592) (lf 16577896665) (lf 16577896665))) (node (node (lf 532509) (lf 139649252352126) (lf 532509) (lf 532509)) (node (lf 4094074925) (lf 819750800967778350) (lf 4094074925) (lf 4094074925)) (node (lf 139653010940118) (lf 90170355744804) (lf 139653010940118) (lf 139653010940118)) (node (lf 3514795) (lf 7969732108252646506510) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9518673074317735018500) (lf 3473693) (lf 8707908115977032499214) (lf 9518673074317735018500)) (node (lf 1400995) (lf 918829992434565166) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1008911880922333248) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 1044926383417786406) (lf 942187) (lf 942187))) (node (node (lf 79174032212100) (lf 3260741) (lf 9076680872263355498518) (lf 79174032212100)) (node (lf 15772016811) (lf 7084252365015470014480) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 954862082686779444) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 1130537660848177232) (lf 1908965) (lf 1908965))) (node (node (lf 26939175854089) (lf 3162487) (lf 1062957271447273520) (lf 26939175854089)) (node (lf 12148170899) (lf 138549740404760) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130522262853320712) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 6789077433839769534472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 123151745048600) (lf 1098992666878574672) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 954855490448949276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1130485979774369812) (lf 14564384981) (lf 14564384981)) (node (lf 2089211) (lf 747674507178983436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1044916484390125588) (lf 1089541)) (node (lf 125906229436549) (lf 1144014371850010678) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862534705) (lf 1144052855092527228) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 138003205521456) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674763) (lf 3244369) (lf 972867685371478052) (lf 42334217674763)) (node (lf 95119232770189) (lf 1144006673993547792) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 918839882200711232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 1099005862830047336) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697043081) (lf 3359103) (lf 1108015258624950320) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 819754091852234776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 1130484879725854732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547861) (lf 1044909887320358920) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846103) (lf 89620667236380) (lf 1108015259296120940) (lf 48932092846103)) (node (lf 12416639145) (lf 810733699665920028) (lf 12416639145) (lf 12416639145)) (node (lf 1728715) (lf 1130534358286712852) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 8707745985290935238668) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 9076680871163843870740) (lf 11074117765)) (node (lf 127004935774343) (lf 116559171977288) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953868503918762827780) (lf 7896071249239915102252) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3473755) (lf 8707836070477622345764) (lf 95117487743109)) (node (lf 26941189316623) (lf 7527136352371890192400) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 1008923970718318664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 138004682244206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29138736029715) (lf 783715955024183312) (lf 9076861034940148318264) (lf 29138736029715)) (node (lf 9002839869819446395028) (lf 918839882200645656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 1130531059214909452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880247) (lf 7969930263337716285448) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 107214598897718) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564827) (lf 7822338307344378200092) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 972862741730230294) (lf 15101305037) (lf 15101305037)) (node (lf 1729453183866765376) (lf 6051207674188580175886) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 10134560903) (lf 3309881) (lf 747680004737122326) (lf 10134560903)) (node (lf 128104447385737) (lf 92368640606224) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028805) (lf 7896026214343152943150) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 1130533261996294212) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154255887) (lf 3342697) (lf 8781623047872106397734) (lf 3154255887)) (node (lf 1071952929991475342) (lf 85766739034136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 698139315229851656) (lf 6510223433) (lf 6510223433)) (node (lf 16040960209) (lf 7969633025762309292040) (lf 16040960209) (lf 16040960209))) (node (node (lf 810733704834072708) (lf 13087604760) (lf 9076843027138708570180) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 1144026463994478616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951382) (lf 85221681004558) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577667257) (lf 7231763265011608305676) (lf 16577667257) (lf 16577667257))) (node (node (lf 794649) (lf 810742501865848876) (lf 794649) (lf 794649)) (node (lf 8389107757) (lf 1008901985317683246) (lf 8389107757) (lf 8389107757)) (node (lf 8657838169) (lf 936838890701586468) (lf 8657838169) (lf 8657838169)) (node (lf 3227913) (lf 9076536752677232869390) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 6789077440436839301140) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1135014320159031342) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 116559507521608) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885))) (node (node (lf 92368641532036) (lf 3211591) (lf 9076734915458884042774) (lf 92368641532036)) (node (lf 59926672416811) (lf 8264843985735028801552) (lf 59926672416811) (lf 59926672416811)) (node (lf 5167996939) (lf 8265096207105371308084) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 138002668978256) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 3309943) (lf 1044949469739221040) (lf 44533509398543)) (node (lf 16308920467) (lf 94562832187416) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1130533257969762312) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 8781325793804024987656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 138551552344088) (lf 1044953869396541528) (lf 963870385950048390)) (node (lf 35737953558553) (lf 6641602571436743295004) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 85222083657748) (lf 761931) (lf 761931)) (node (lf 70926889558125) (lf 8707610877302113878028) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 954868685058244672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 130852286480432) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674757) (lf 3424597) (lf 7969876235535350530084) (lf 42334217674757)) (node (lf 130304812884133) (lf 7527046280379342618640) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 1135012667535720512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 138004279591016) (lf 15906726061) (lf 15906726061))) (node (node (lf 114358941237388) (lf 3473791) (lf 8560172056890246201400) (lf 114358941237388)) (node (lf 101716973740197) (lf 963869282075574296) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 7969822176946659196936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 963859940924637212) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526441) (lf 819740898920677404) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 137998642446356) (lf 1663131) (lf 1663131)) (node (lf 14093889002893577470014) (lf 9076734909961325903884) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 9076734914359372414996) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 1008918477656555596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 954857684640268332) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1130534360702631992) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3375457) (lf 9076843009546522525732) (lf 112711552868493)) (node (lf 34637770711055) (lf 9298023783451228373008) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 9298167931624653324364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 5460866824533992112136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 864780748316999696) (lf 7969930296323065118788) (lf 46731190542357)) (node (lf 31339772796967) (lf 1135012667535654936) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 1098963530625744908) (lf 5839151127) (lf 5839151127)) (node (lf 16577781975) (lf 8560262102494514708488) (lf 16577781975) (lf 16577781975))) (node (node (lf 990878240020267148) (lf 13087604808) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 783720904437121068) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 8781325797102559870990) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 882787994900496406) (lf 11208417415)) (node (lf 1044928033423917192) (lf 864770297587499024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416009) (lf 9371810776238875213870) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1107993270875504708) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 3260781) (lf 9076843010646034153510) (lf 96216999387271)) (node (lf 26941189365777) (lf 1134992876326060056) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396644407632368042000) (lf 738675560167014408) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15973843176) (lf 666607514862911496) (lf 15973843176) (lf 15973843176))) (node (node (lf 7822230220957683957892) (lf 98966985670680) (lf 1062957272789778500) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 1008923970718318616) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 882783600545136654) (lf 48934106603545) (lf 48934106603545)) (node (lf 15638143161) (lf 666609713886167052) (lf 15638143161) (lf 15638143161))) (node (node (lf 1946361873) (lf 107213927022636) (lf 1946361873) (lf 1946361873)) (node (lf 12953559213) (lf 918833291304992820) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 1071946881670430756) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457291) (lf 972855590743572494) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8559964871516177481748) (lf 1335431)) (node (lf 99517413531813) (lf 98966985834548) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 954875282463555660) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 137999850405926) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3375437) (lf 8707908120375079010326) (lf 11476770955)) (node (lf 26941055082509) (lf 783718703803252752) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 963870381587365942) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130533263338471512) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 3219847) (lf 1044953867785797680) (lf 5435957261)) (node (lf 64324987412517) (lf 1144008871808172056) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076869) (lf 1130537656016338952) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549875) (lf 7969732104954111623176) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 107213659275292) (lf 1098997064925085784) (lf 13745439023113)) (node (lf 1405154423445291032) (lf 7527046286976412385308) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658419772) (lf 972854491231944716) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 8707691946493453205524) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1008911876090232867) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953567416) (lf 7822230229749414133804) (lf 12953567416) (lf 12953567416)) (node (lf 7852564549) (lf 135250333057072) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 7969930278730879074340) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 783705504831881232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 9298077853035035983936) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1130537662727225452) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 3342721) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 101716973625493) (lf 100060390408216) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 65428660084791) (lf 7674728314962298044424) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5972893705) (lf 1144003926019784732) (lf 5972893705) (lf 5972893705)) (node (lf 11585104751533025017898) (lf 7822284264148849655836) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678910) (lf 972854493916626956) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 972858891963138068) (lf 2617319431)) (node (lf 101716168335525) (lf 1008922877850550356) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276495052932) (lf 8265060173910305767468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 860263) (lf 138001058365496) (lf 860263) (lf 860263))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 828753599491670054) (lf 7526974222789667537028)) (node (lf 91277957943850287122169870) (lf 1134986279256653840) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747471) (lf 9371954912317672259668) (lf 7449747471) (lf 7449747471)) (node (lf 16040943791) (lf 7969624018563054534664) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840614172431630340) (lf 954870333050617872) (lf 936856483223175236) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 117653516124184) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 137998105575436) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 9076770936559321677832) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 188431) (lf 123156577935456) (lf 188431) (lf 188431)) (node (lf 1548349) (lf 918828893258481708) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1130538756467507222) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 738668407435853838) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 82471962411030) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1008885487810838544) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 9371954891426951331886) (lf 48933703852101) (lf 48933703852101)) (node (lf 197919140266084) (lf 972891879123910736) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95667176464522) (lf 3285391) (lf 936849882931986480) (lf 95667176464522)) (node (lf 1369129474381430828) (lf 98967321215000) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206673) (lf 137997836484616) (lf 15101206673) (lf 15101206673)) (node (lf 15839592656) (lf 7969660047360073564168) (lf 15839592656) (lf 15839592656))) (node (node (lf 1677910023) (lf 10939334680) (lf 8560262142076933308496) (lf 1677910023)) (node (lf 100617327796375) (lf 1144037459110920216) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 1044920335231418382) (lf 53332287332425) (lf 53332287332425)) (node (lf 1108019664322756792) (lf 8559955859918876213260) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 4362280977) (lf 1008913530458210348) (lf 4362280977) (lf 4362280977)) (node (lf 12685058205) (lf 864791195288076342) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 91269867372582) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244301) (lf 8707745986390446866446) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 8781623034677966864398) (lf 286725)) (node (lf 352291) (lf 878307492130979886) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 105564391145536) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 936839992360697894) (lf 827427) (lf 827427))) (node (node (lf 9740205143287027277828) (lf 3178821) (lf 7969876227838769135638) (lf 9740205143287027277828)) (node (lf 11611234443) (lf 6420169578360718196752) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 7896071253637961613364) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 1071971070926241872) (lf 1908967) (lf 1908967))) (node (node (lf 1140973581) (lf 3277173) (lf 936856480001851440) (lf 1140973581)) (node (lf 7717953587) (lf 116559507521560) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 936833943771676680) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 9076464691784659927048) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 116561319460888) (lf 9076861048134287851600) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 864783497901375516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 1130538755930636302) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 7674584201973245181964) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3260709) (lf 828743699055116308) (lf 1335443)) (node (lf 125905424130181) (lf 107214598111286) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 1008923975550238806) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 114359611818032) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 3408207) (lf 7674593222366639472676) (lf 15944059559947)) (node (lf 59926403915789) (lf 918826692624613392) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8265105215404137693238) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 1062977065811017832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724190736521) (lf 3473789) (lf 1062977062656868400) (lf 79724190736521)) (node (lf 64325524299797) (lf 1008901980485435416) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 698136016963354636) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 882780298319101960) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 810737553593761820) (lf 9076870070726705397868) (lf 5972893719)) (node (lf 12416639157) (lf 9371720694350722990108) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130531059751780372) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 828739305840508940) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 8707745989688981749780) (lf 11074084997)) (node (lf 127005338443943) (lf 1144021520621748288) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 864785691287486508) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1130511270958104632) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3359067) (lf 9076734923155465437220) (lf 95118293049483)) (node (lf 26941189349415) (lf 7084369458605781860368) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 9298167925027583557696) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1099009161364930670) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 92369916657680) (lf 972878683172438072) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1135007169977434136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 972862741059141644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798700558169410289718) (lf 9002893888271801679880) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 98967321215011) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 954848888547246108) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165)) (node (lf 70927023841345) (lf 9076861010750892507148) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 188423) (lf 3178809) (lf 7231862349700968775702) (lf 188423)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468229559387750406) (lf 7084360467899201519662) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 7986798631) (lf 1044942876092203076) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3228009) (lf 9076734924254977064998) (lf 1171471)) (node (lf 131404458745999) (lf 810733698323546136) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 698134917183275016) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 630578723212591112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 89620666875928) (lf 9076770969544670511172) (lf 99516339626117)) (node (lf 65424633159703) (lf 963882476215304216) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 738675560569667598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896633) (lf 1062924287440945160) (lf 16577896633) (lf 16577896633))) (node (node (lf 794653) (lf 139651064332414) (lf 794653) (lf 794653)) (node (lf 4094074909) (lf 864786797241565230) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 9076842997451894620174) (lf 1106053)) (node (lf 1466531) (lf 918841538044854318) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 1135012670488936512) (lf 516151) (lf 516151)) (node (lf 13060808272824844976162) (lf 1130531060959739942) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 756683911430455428) (lf 3293509) (lf 882787998927192086) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 702640711539064848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 963869282075738164) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241449) (lf 1107999867945271376) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898505) (lf 3211639) (lf 1098986069003108400) (lf 44531361898505)) (node (lf 16308936883) (lf 139649252048920) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 7231799291609604079624) (lf 2007157) (lf 2007157))) (node (node (lf 100065692762246) (lf 123156241842200) (lf 8707908156658962727000) (lf 100065692762246)) (node (lf 1515577) (lf 963862689703706652) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 738675560972320788) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 7231871351402665394188) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3211559) (lf 1071938082557001748) (lf 872488965)) (node (lf 6641602578041397330052) (lf 105564055601216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575993) (lf 7084333445201925619756) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 127553751547952) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3342675) (lf 7674674287159932289060) (lf 24740957921293)) (node (lf 130303739125925) (lf 6420241635954756255760) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 954868679756546112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1130537662458789992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724123619464) (lf 3383707) (lf 129750962896944) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 864790088797028376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 698140415009931276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547829) (lf 74775381016584) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677893641) (lf 107212853280796) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703145) (lf 7527082315773431414812) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056403) (lf 1098963531162615828) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9076680866765797359628) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 882786899415564308) (lf 13221601413)) (node (lf 100617059360903) (lf 138551552344136) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755716) (lf 8265006130714777223212) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3490139) (lf 9076770951952484466724) (lf 112709673787525)) (node (lf 61026184060967) (lf 7822284257551779889168) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 1135024762163740744) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 878297594512916496) (lf 1062950675720011832) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 954868679756480536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 8560226073697495678984) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038557708) (lf 105564391891008) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2056383) (lf 8265060165114212745244) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1130522263792844822) (lf 16980386013) (lf 16980386013)) (node (lf 1729453183732547648) (lf 6124994650483552600078) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 8781397859094644441110) (lf 11208302727)) (node (lf 128105521160329) (lf 774698303697911824) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899512329) (lf 8264961095818015064110) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831))) (node (node (lf 122887) (lf 3539307) (lf 9076770953051996094502) (lf 122887)) (node (lf 1071961176664260750) (lf 918820090991050776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436416017) (lf 1130484879457419272) (lf 5436416017) (lf 5436416017)) (node (lf 16040927441) (lf 8559928836122088685576) (lf 16040927441) (lf 16040927441))) (node (node (lf 954848892909928580) (lf 94568939094040) (lf 1044942874280263748) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 963886874261880856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 137998239137806) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 7969633027961332547596) (lf 16443580633) (lf 16443580633))) (node (node (lf 532497) (lf 819749701120606252) (lf 532497) (lf 532497)) (node (lf 8389107741) (lf 819754099502661684) (lf 8389107741) (lf 8389107741)) (node (lf 8657838161) (lf 1130517866685792292) (lf 8657838161) (lf 8657838161)) (node (lf 3260681) (lf 738668412804562958) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 7231799298206673846292) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1144009973803499566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1040447) (lf 117659019165768) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3260743) (lf 936831194455736342) (lf 1006739467)) (node (lf 24741897609229) (lf 9297861653864642740240) (lf 24741897609229) (lf 24741897609229)) (node (lf 876619) (lf 9371954894725486215220) (lf 876619) (lf 876619)) (node (lf 109412288176133265261412394) (lf 1044953871208480856) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1140957193) (lf 3342711) (lf 1062963868517138480) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 918828887084204056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 1071941932593037320) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798484) (lf 9076473698983914684424) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117659959222406) (lf 139648916504600) (lf 9076861052532334362712) (lf 117659959222406)) (node (lf 35737953542169) (lf 6715389547731715719196) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 137998641790996) (lf 680011) (lf 680011)) (node (lf 70926889558077) (lf 828739301008605196) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7674674278363839266836) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 954870336271843392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 7084360466799689891884) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 138004682096688) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3473749) (lf 8707745998485074772004) (lf 42334217805837)) (node (lf 130303739076749) (lf 9297933711458680799248) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1144019866924679232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 1071986464089030764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114358941237384) (lf 3506559) (lf 8707746009480191049784) (lf 114358941237384)) (node (lf 99517816152213) (lf 1008905279020367896) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 1130494775330652172) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298262528114529304756) (lf 8560117987306438590472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48929945329673) (lf 1008895937198424092) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992488) (lf 7896026204447548293148) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093889002893577404478) (lf 8560262104693537964044) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1105927) (lf 3391797) (lf 936830094944108564) (lf 1105927)) (node (lf 8486285992611741450374) (lf 963886879429279828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276964839618) (lf 963864884029227052) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 1130537659237564472) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3408225) (lf 9076861023945032040484) (lf 95118293049477)) (node (lf 61026049777679) (lf 918813493921644560) (lf 61026049777679) (lf 61026049777679)) (node (lf 663627) (lf 9371954907919625748556) (lf 663627) (lf 663627)) (node (lf 8523735087) (lf 6051162634893771505672) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801155093) (lf 878307490117713936) (lf 8560226106682844512324) (lf 46732801155093)) (node (lf 65424767508531) (lf 1144019866924613656) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 1107970729880502284) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 8707836055084459556872) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282651873428) (lf 116559508168788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 810742502201393196) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1071941933532561430) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9076473702282449567758) (lf 3219847) (lf 3219847)))) (node (node (node (lf 747680011046158471) (lf 3506491) (lf 936831191234248726) (lf 747680011046158471)) (node (lf 8560118005452542083208) (lf 79169669234704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047159881) (lf 8265060175009817395246) (lf 7047159881) (lf 7047159881)) (node (lf 1108016365787996326) (lf 1130538759554515012) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 783705509597364358) (lf 3309933) (lf 9076861025044543668262) (lf 783705509597364358)) (node (lf 35737416622097) (lf 1144000075715018776) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206733) (lf 747682759421771784) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 6789068426640514777096) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 954862087519248516) (lf 100066497314840) (lf 1071964472044535876) (lf 954862087519248516)) (node (lf 101717107859607) (lf 1135024762163740696) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1130511268139532302) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306680024) (lf 6789068428839538032652) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 4362313753) (lf 918828892922937388) (lf 4362313753) (lf 4362313753)) (node (lf 12953559197) (lf 954862088324022324) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 1098968479434702884) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490059) (lf 828740405352136718) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1597575) (lf 3211553) (lf 8781325800401094754324) (lf 1597575)) (node (lf 95119098552453) (lf 107214463893556) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 963882481718313036) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 101165472088112) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3391821) (lf 9076843001849941131286) (lf 13624254603)) (node (lf 59926672416805) (lf 810740301567524880) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 7896125297933001785398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130534362850115672) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 3375485) (lf 1062968266563715120) (lf 44533509398541)) (node (lf 33538930286613) (lf 810743593928343576) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 1107970729612066824) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 9076536749378697986056) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 774708756574732316) (lf 9076861061328427384936) (lf 31337759301653)) (node (lf 1405158271937331224) (lf 7822194192156302082076) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810635) (lf 936833944576983060) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658288700) (lf 1044912086343614476) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 828743703887020052) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1008911880586788928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953551032) (lf 9297969755648862617644) (lf 12953551032) (lf 12953551032)) (node (lf 7852564517) (lf 138005219033136) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098436) (lf 3539287) (lf 8560226089090658467876) (lf 81000834017453136398098436)) (node (lf 1062952877763674252) (lf 7527055287578597376016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301381) (lf 7896161332227578953792) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1108015261108060268) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 89619861536784) (lf 9076734934150581715000) (lf 10134659219)) (node (lf 134702591025317) (lf 918834384642424856) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1130504670935449612) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162423) (lf 7969876220142187741192) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5973155865) (lf 94569275613228) (lf 5973155865) (lf 5973155865)) (node (lf 1564861) (lf 7896071240443822080028) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 85222217875478) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443547838) (lf 8707908114877520871436) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 73735) (lf 3359031) (lf 9076843000750429503508) (lf 73735)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9298077842039919706156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 936856485035114564) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7969876236634862157862) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 1143993478645612560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 909387) (lf 9372081019704308629600) (lf 909387) (lf 909387)) (node (lf 17114718439) (lf 8559919828922833928200) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371454885892) (lf 963877532305375248) (lf 8560262135479863541828) (lf 83418980840616371454885892)) (node (lf 65424767508503) (lf 123151745351704) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 698139315632504846) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310192311) (lf 972852294893371400) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 157234323701774) (lf 123158389915744) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575925) (lf 963864889532268588) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 82471963025430) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 6789140487533087719438) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 7231952421693516349462) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 1134986279256260624) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 7896026217641687826484) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1130522267685158992) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667176464518) (lf 3482023) (lf 972878680487821360) (lf 95667176464518)) (node (lf 1369121227842879504) (lf 100066832859160) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123159329734800) (lf 828747552714588168) (lf 123159329734800) (lf 123159329734800)) (node (lf 1990771) (lf 8559955857719852957704) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 13086818328) (lf 9076770976141740277840) (lf 3691192343)) (node (lf 105015642742935) (lf 1144052852273938456) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 1130531059349127182) (lf 53332287332377) (lf 53332287332377)) (node (lf 135255501242552) (lf 8559964867118130970636) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 6509764625) (lf 1135014320024813612) (lf 6509764625) (lf 6509764625)) (node (lf 16980091061) (lf 100066833006646) (lf 16980091061) (lf 16980091061)) (node (lf 123709958062288) (lf 137999849750566) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260685) (lf 9076680867865308987406) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 9076770939857856561166) (lf 90119)) (node (lf 1351843) (lf 95668450951214) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 918839888374759488) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 1130517866820010022) (lf 876647) (lf 876647))) (node (node (lf 92918464454791) (lf 3195205) (lf 8560172038198548529174) (lf 92918464454791)) (node (lf 15772000427) (lf 6641530507245635469328) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 8265006135112823734324) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257833) (lf 1130534362313244752) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175854093) (lf 3309941) (lf 972885277557686320) (lf 26939175854093)) (node (lf 7717969971) (lf 117659019165720) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 1130517864806744072) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 666607520231620616) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 117658683621400) (lf 1062963869859545168) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 92369446305820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 137998239793166) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007731) (lf 7969732107153134878732) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597587) (lf 3309861) (lf 936830091722620948) (lf 1597587)) (node (lf 99517413499013) (lf 918834390481076278) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567473) (lf 1135030262674980960) (lf 70922862567473) (lf 70922862567473)) (node (lf 1990819) (lf 138002668585008) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3457359) (lf 747687706687225892) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 963862688898400272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 9298122883533751631926) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1071984265065775208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059469) (lf 3506557) (lf 1108013059601662000) (lf 114908697059469)) (node (lf 64324987297813) (lf 1135002771930857496) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1130481581190922252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549845) (lf 936823494652854280) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759301641) (lf 819744752848519196) (lf 9076897092324469669996) (lf 31337759301641)) (node (lf 106115288719529) (lf 7084333436405832597532) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 1062934734143586324) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703804) (lf 7969876222341210996748) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 8781532965983954173972) (lf 13221568645)) (node (lf 100616656707719) (lf 112155286896675) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 7527136367765052981292) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 936849887965347896) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 3391835) (lf 936838891037130788) (lf 112710479093899)) (node (lf 61026184060971) (lf 819734301850910736) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886822541) (lf 9371954901322555981888) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1130537662861443182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 774708755769425936) (lf 8707908139066776682552) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1144014369366392856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 1130522263121756172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783987) (lf 9076680864566774104072) (lf 17114783987) (lf 17114783987))) (node (node (lf 1286173) (lf 98967322124340) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1008892084880998428) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 936833944711200790) (lf 8389369885) (lf 8389369885)) (node (lf 70927023611969) (lf 5534689832924518449166) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 319495) (lf 3211577) (lf 7674584207470803320854) (lf 319495)) (node (lf 101716168319113) (lf 1144052854756982908) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416069) (lf 8264952088618760306734) (lf 5436416069) (lf 5436416069)) (node (lf 843815) (lf 1130531062973005892) (lf 843815) (lf 843815))) (node (node (lf 3154255887) (lf 3260777) (lf 936839990548758566) (lf 3154255887)) (node (lf 855780147877691534) (lf 819740897712504856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 698136016694919176) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 6051171642093026263048) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 107212852920344) (lf 972885280242204740) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 1008918473160097816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068054) (lf 747682759824424974) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577798361) (lf 1071931486695702536) (lf 16577798361) (lf 16577798361))) (node (node (lf 204817) (lf 783720904101576748) (lf 204817) (lf 204817)) (node (lf 8389107765) (lf 95668786495534) (lf 8389107765) (lf 8389107765)) (node (lf 70925010280529) (lf 882795697320525860) (lf 70925010280529) (lf 70925010280529)) (node (lf 3178761) (lf 8781388847497343172622) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 9076861011850404134926) (lf 1138821)) (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1144019869743693888) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581))) (node (node (lf 92368171745412) (lf 3342661) (lf 8560226081394077073430) (lf 92368171745412)) (node (lf 1417261) (lf 7526974222785304559632) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7822338320538517733428) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 1130538760359821392) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 3252619) (lf 1107993268392067120) (lf 3288473615)) (node (lf 12282388627) (lf 819749693805658136) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 7674521149379438624776) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117657878806662) (lf 123158389325848) (lf 8781695132953935151192) (lf 117657878806662)) (node (lf 35737953558581) (lf 1008898685977493532) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 747682760227078164) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 7969741114352389636108) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1107966880112836628) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 107215269199936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575985) (lf 783720897994670124) (lf 8657575985) (lf 8657575985)) (node (lf 7852597349) (lf 138004279394352) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3375445) (lf 828752499980042276) (lf 42333143965709)) (node (lf 130303739125901) (lf 7084324422609508073488) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 963875879145504832) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484331) (lf 1108013062084804712) (lf 16980484331) (lf 16980484331))) (node (node (lf 936828446616682632) (lf 3408255) (lf 7674728341350577111096) (lf 936828446616682632)) (node (lf 93091568025196665124454420) (lf 98960878764056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443416757) (lf 7231952413996934955016) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410069) (lf 918841536836894748) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 7896017197248293535772) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 882782501369053196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 8560226080294565445652) (lf 11074183301)) (node (lf 127005875364007) (lf 139651063988296) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565910847266820) (lf 9298023798844391161900) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 1062950677531951160) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3539291) (lf 972867688056160292) (lf 95118293082253)) (node (lf 61026184060943) (lf 7896071233846752313360) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 1144031961552699464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 138005084897396) (lf 8523735147) (lf 8523735147))) (node (node (lf 46732801122323) (lf 810737552788455440) (lf 1071957874974769208) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 963875879145439256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986683991) (lf 1071941932861472780) (lf 7986683991) (lf 7986683991)) (node (lf 17114783959) (lf 9076734907762302648328) (lf 17114783959) (lf 17114783959))) (node (node (lf 121506572181645) (lf 107215269986368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 7896161312436369653788) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1044920335768289302) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 675618012652552206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 747680010105831446) (lf 10134610055)) (node (lf 828755251310133384) (lf 783705503086870544) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973352521) (lf 864786790799114286) (lf 5973352521) (lf 5973352521)) (node (lf 16577847527) (lf 1130534361507938372) (lf 16577847527) (lf 16577847527))) (node (node (lf 385039) (lf 3195245) (lf 972868787567788070) (lf 385039)) (node (lf 1071961176664227982) (lf 963856087935844376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 5534689829625983565832) (lf 15906709713) (lf 15906709713))) (node (node (lf 954862087519248530) (lf 107213926793240) (lf 8781713136357328388164) (lf 954862087519248530)) (node (lf 101717107957927) (lf 1008922871206674456) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1130504671069667342) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 8559928838321111941132) (lf 16443580601) (lf 16443580601))) (node (node (lf 794641) (lf 878307491996762156) (lf 794641) (lf 794641)) (node (lf 95509714830349899516968988) (lf 864790095776448564) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12987084341976316444752) (lf 1044925283906158628) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3293449) (lf 7969741115451901263886) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 7674521155976508391444) (lf 1138823)) (node (lf 10773348927598900822020) (lf 819754099167117364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 123156577386568) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131))) (node (node (lf 9814001136676590682123) (lf 3293511) (lf 9076770944255903072278) (lf 9814001136676590682123)) (node (lf 59926403964965) (lf 9371648630159615164432) (lf 59926403964965) (lf 59926403964965)) (node (lf 614411) (lf 7896071254737473241142) (lf 614411) (lf 614411)) (node (lf 16040960235) (lf 1130531064315183192) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3449251) (lf 1107999865461932080) (lf 26939175837705)) (node (lf 1482805) (lf 963864884028997656) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1130534357481406472) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798452) (lf 7231862342004387381256) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 963870385950048390) (lf 139651063988248) (lf 1062968267906056280) (lf 963870385950048390)) (node (lf 11511056563710617616408) (lf 7084324429206577840156) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1558312547454173258) (lf 1130504671472320532) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 70926889492541) (lf 882782497342357516) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 7969822183543728963604) (lf 2483134469)) (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 810742495758942252) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 134150821412912) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 9076680879959936892964) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 9371720687753653223440) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 7896125303430559924288) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1130534364192292972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941221000) (lf 3539327) (lf 9076680890955053170744) (lf 114358941221000)) (node (lf 134702322573461) (lf 1144013269854748696) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 85221546786828) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 8707691939896383438856) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 1008913529384468508) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 864776895194464284) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130493676490096662) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 8707836057283482812428) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 8560262109091584475156) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 963886881576763476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 954875284410613892) (lf 1008900880974020652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944167) (lf 1130538758749208632) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 3490145) (lf 972868784883105830) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 963849490866438160) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 909393) (lf 8265105231896812109908) (lf 909393) (lf 909393)) (node (lf 13503584176538450182190) (lf 630578717843881992) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46732801187861) (lf 89619861930000) (lf 8707800059272789360708) (lf 46732801187861)) (node (lf 65425170178103) (lf 112155286896664) (lf 65425170178103) (lf 65425170178103)) (node (lf 7986667543) (lf 1130538755796418572) (lf 7986667543) (lf 7986667543)) (node (lf 16577650871) (lf 8781623031379431981064) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282651873420) (lf 116561320149076) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 864785697729937452) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1130534358420930582) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 675618018021261326) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3522875) (lf 1044917583901753366) (lf 1122313)) (node (lf 1044936279962468488) (lf 954842291477086224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973286921) (lf 8265096203806836424750) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 107762542444612) (lf 1908841) (lf 1908841))) (node (node (lf 79174434898054) (lf 3342701) (lf 1071947979370119206) (lf 79174434898054)) (node (lf 35737416605713) (lf 94569274638360) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 1130494775062216712) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973843152) (lf 7231790284410349322248) (lf 15973843152) (lf 15973843152))) (node (node (lf 1237015) (lf 105564055535640) (lf 1098986069808808004) (lf 1237015)) (node (lf 135802102669479) (lf 1144031961552699416) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 936833944174329870) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306679992) (lf 7231790286609372577804) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6509797401) (lf 918841537910636588) (lf 6509797401) (lf 6509797401)) (node (lf 16980123837) (lf 963869287578779700) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764496) (lf 90170356400164) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 7969876223440722624526) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 9002686729286012026900) (lf 1204363)) (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 1008918477992099916) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 138001057775664) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3440973) (lf 9076861016248450646038) (lf 13624270987)) (node (lf 33538393350157) (lf 819747500822282256) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1130538760896692312) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473609) (lf 3391869) (lf 1071975465952673840) (lf 3288473609)) (node (lf 31339638464533) (lf 864786790262095896) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1130538755527983112) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 738665114269679624) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346069) (lf 878296495806578716) (lf 1062977063999078504) (lf 48929945346069)) (node (lf 1405158271937314840) (lf 7895981168451274506268) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 1130517865612050452) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672121417788) (lf 1062926485121531916) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 7674728321559367811092) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 7084369473998944649260) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 10402922544) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3178841) (lf 8707800041680603316260) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 7895990169053459496976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 8265096213702441074752) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1108015258960576620) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 107212047581200) (lf 936849886153408568) (lf 12013707411)) (node (lf 134702591025301) (lf 954863182198259736) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 882790748511567884) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 8560172030501967134728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48932092846089) (lf 107213927809068) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 8265006121918684200988) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 137998776008726) (lf 6241820749) (lf 6241820749)) (node (lf 1148555359906676926) (lf 9003056020057410568204) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 1044916486001197076) (lf 2617368583)) (node (lf 128104447402149) (lf 1008923977362178134) (lf 128104447402149) (lf 128104447402149)) (node (lf 712777) (lf 9371864818334892130348) (lf 712777) (lf 712777)) (node (lf 909415) (lf 1130517868833275972) (lf 909415) (lf 909415))) (node (node (lf 7527046286980976582794) (lf 3342691) (lf 8707745999584586399782) (lf 7527046286980976582794)) (node (lf 131403384971431) (lf 9371864802941729341456) (lf 131403384971431) (lf 131403384971431)) (node (lf 909327) (lf 85221278965768) (lf 909327) (lf 909327)) (node (lf 16040911023) (lf 8707493781512778776584) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371656237060) (lf 1135014318145765392) (lf 8707836088069808390212) (lf 83418980840616371656237060)) (node (lf 30239992635415) (lf 138546787188760) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1130484879860072462) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372058511608756486326) (lf 9076842994153359736840) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237593) (lf 138549740724348) (lf 237593) (lf 237593)) (node (lf 4362575917) (lf 1008900885806055468) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 137998776664086) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 7674674279463350894614) (lf 9740205138888510980100)) (node (lf 7181017131) (lf 1143993478645219344) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 8264961099116549947444) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 1044949473161969744) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667109314694) (lf 3473779) (lf 1044936275599491120) (lf 95667109314694)) (node (lf 1369129474381430800) (lf 105564391079960) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 1130504670667014152) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 8707529810309797806088) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838675991) (lf 112161125400600) (lf 972891877311971408) (lf 5838675991)) (node (lf 135801968320663) (lf 774711505353801756) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 1062934733740933134) (lf 48933972287513) (lf 48933972287513)) (node (lf 134155989614776) (lf 6125057699778824273932) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10625756967207180632080) (lf 1144008874291871788) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 12684992669) (lf 918834390816620598) (lf 12684992669) (lf 12684992669)) (node (lf 123709823844560) (lf 1130504672680280102) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293453) (lf 8560226076996030562318) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p33769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac3e55319a1760824336931904c648f412b906706ee15440d48567160d4c6685d805d215a06fc04187f110f62264461931b218a4c8498c9066a64342ec2a8931f8b0a17ac863531d85423e1298dc6630a9e119298cc66d04120dfc98bc69104ad4bd697a8834a5c70d64191925525c54c56006801d0c9e14dc22d53138a760cfc0b8531191a220ca987d30725e14c362d284c8a61718b433f53098cde1d7c2aec6210dcd156e2ae855b0b694c1e33f9305a4ce2382981c1bb01054c06166823a8ad318ec28e844e8acf159c2d18568a5ff1c0c3278628a5fb147c22752fb8c9e14dc93551c5887e471297cc1a101014bde1b292e2a5eb21ec475867aa5e706a42a88b5aa5e3198c2ab8464a5df4b4402e88e901024bb646887ee871301ac0474387870e0f1c1c452eb8082049495c525984024962971c20325c54ba6008800d03194b9e006818ea5cb080c11d928901014b8e32e806304794b86101813b033a0d6411e92df830e20c447d8806869f09b4048434b869e0efc1a552dd8b9217742fb52db87c20f741ef8c3c98574b6c3e487c718554b6e61387c5185106562cf8599083e1ef20c8c1950032064296cc75124714b5e09e816aa5ab0f141de87bea5a7249441dc8fd10754b4632d867ea59f09f416d52cd8ca608d2299c5330b694b2e0f381ed12ed4b2620e8380a58f04f40c752c58daa1384961c89d12422292960c1e703de2c928dfc2db0f0a46fa95fd227073d4af643d88ea842b080401b82a504294aee09e8170905319fc10082a5006e20a295cc09901b94ade04c8028a557058c95552b584124ace3398258a563106490052ad8766024a2ffc1ef255917f62ff85990bf924de49b88778776220c43b52af86d224c4430c91710c14ab60f381e115e14aae2ea81d4a55307bc0f381ed16a1075e0e081d6a54f0ecc21952a583da079c0f08ae8a547026406d52a1838a070406d529f8a0e1c2a94ec91b12054a6e04c80f6a533082c1428028a52f0d6c11e5295883210ca949c01b0c514a060189280a523019c232490591f62412776c1111dd94a3e028816ca51b08243388628a51708f4944c0fd0fcd4a1e0a1855b0a214a160998090a50701a40995281840211cc02d821524ff01fc410c82124fb246c3f4527b91ca49e6487884ca4ef19f411d927581fa2382939c919109149c603f926f912224643f3526d924622ce48b88b2a4d710fc023845aa4d3014422d4407880e10c2933c919112149961ad8bfca4c7080410a5261976e07a4575479b8f061e6a92fc06b0115404e0d681a10372404a92ec1e314e51e663c187989b133624677819919d536260d681a11b111c163c68704a4b718c423e844c8e0b1c142da5259863e18cc01d8216a4af18c4240867ea4ab0e6c929c82b12322192398c13d02d9038e24885bb0959037e06f800f01c51c863c585e10eba1ef22c9c7310e4218a225ac3eb0d4e1e7a21ec5df087912be2578593096949462dc857b0bdd1eae3c485d30e4e1eb221ec78b08361efa21dc43b15e207e45a8443b83e607ec5df41758bae1eaa0b7c16f002205d2049c43d077a10ea048c093001a0242927c06b012149360288456a497007c00c80f68fab002c3ea87d2a4931a7424e5247813a12e406e52458f161d1c3de85a30e15490e49588d2a48310843e0523f8c8a115291ec20906ea098c12b523b8c66085291cc41f0f7548de33682568faf195c34047d190ca21a43e887d71216239c3a286030cfd484e0009212a46b0c441ec523386120e0a918c05102e148be19190c2a45b2464470522b8fae23042c15229827a064a3e0c78b0f81489e473922591f621a2911c43f040e014c01452218a0a16d2262c64b098a117290fd21f0cfd241e14182b691f3246447c47db8fb6241a6c0cd831b0216d290fd21911c54876329805308b1486e468888ca433246c4105217871e2bea90ac13d009e0d0c0b8482991d608543efc7df105102860e280a0a42718c4908c67f241f47a4227520d91f62302905c01f032d470e3f08816914f470c45352098ce6095a903c20904b1481609e818ca407059c0b18028a4030a0c17651f1838247c28ffc3f5087147f644487fb921e1fea8fdc3f7087147e61d98b0ca3df07048f7480391f6200a478c90f11e147de2e584ca9273243c49c51f58f121eaa8f9c91b110d1f863f088a69073248441c48bb91b222ea431c8bb11b2218a8f2c1c123c947c62ec91ef87ea075a8f6c88d11a2209a8d7c5d9235d47962ed91e48f771e2c3dd51eb8cfe47a6443891b11c5479e0e280f6a3cb100c0eb51e390ae245c49151e185060ba28efc0a30d4647628eec92b1239476e105820d07b1476614182bca3af086c1fc82b690ab248442a51d58882110c2da51d386060cb28e8c5010ab1473e18491cd85060fe41ec51cb923e21fa8e4d1c903ea07ec54651c994ea07e457551c783ae074c1fd8170a38b193c22d4881903e03f648c882a81f703ec00b80fc8fcb1f9444048478fca211a46dc7d111b618328dfd1bf0f69470e47e8932a3830b6c8dfc933108723f4421483f925a20fa8dec13d005146ee2828544923f248448f4811925a20428dcc9351033236440c492b925a24aa8dbc3ad236b0fc421951b387f20ae28d8c92b125a21f28d7c1c101ae0ffc0eb47e38fc620320eac1c103a946b635083d50b69) (ReplayFast.packedGroup 6 0x198c85e854b217611a485884771e32011c9b44801808e09940474663a15a42f43b3876d10023c6485490bd0eda430c8638767218a198c852866d1201198e21586ff0cc6019c1ad8085106a20ac43d8919122a21943a283990a9a155c1919067258e408a480d0bd0ece43143b690c30dfe0824132825726f20d4481183231202242c9c3d0b1264b011c047490b8c76149438c4901a17a1db4861854b0ece431437f866312022464485845f0e89200686190c7218a42b42a590bd00ba11b499290b10c8a4a5c8118323100242a2917c35b24aa0212400c1b308560e7c4338869123623ec40088310fda021403d90a50216045c1048fe1245e3e129a3c2a10c6e12a49a35385a4e60bf29c1c0ff05860bf29c0c66704064cbc11d8351058606349bfc01f01fd4b7e1b2855725be4cba9a7c203269d4df60338359035648dc9bdc82b1232219499c53798086023a94bc645252d48be21f804d0132116c01485130a6e04e4917815a921320d438c887b1211240e0338902a6ef177c2fd532988520bfa94bc53924d121b6496886d0775161634786288a97152c02a90bd26521614035806d20ce429433387730ed21dbc85d90c52186154498d86ff06ca4a5a9bac41b08714dce91e926b2161161685e854b26523c643b987692176431c862933b0a9e224448c88bf0b094c8e1019322a6e3047c0415329a65201ac833806926e14ca685680551e324ca485d81bf26e64294988906700de3f8408486671e32015404187f10fde21ec468889910661194997854d06a20642988c55126214dce039807126e54ca69ba807300de42949948fe0a6eb42b402a90670ece1db486290c30cc6155c1ae92f10dfe4a5a994c10926514dce833937183b63f829b7c52517e94db646088fb0fda020a988c667262248de1ac932e8fb7010c04547438eae0e1a2a5c7431e3242f43ed826d0ee61da43b790bb218a430c2a786ff0a96419c99690a500ce4c6c449891b110e023c01580470ad242c22a5c66300ca4bc444b88d112261d141a88365214a082491b45478a8e166c2a547dba15a1f6c85d81bd215242b4863842b26d7024c5a447db8ece1db486290c30dfe1f6c9b4c691011d1f6e0158047008642c4811863b0646149422787db0e314c7e2a7931b1122246445f931ea6cf408c85690c306960c8c59753658362408a9b1c1b121754d860d290baa6bf10fc22d535d835e408a9adc1bd21754c46988846492074cbc0428351120643129acc5d503a54d5e2d585a50ac14d565468ac907ea07429a9d0ad215210a45a48433236e0fd457592d70392408a9a8cbfd10d630129a7c23b05fe49ce939882aa69b0f04173486b882e0e041df8432900b2464402474390d61d0a9a5c35904794c0e21f9302a693180c300855725e20d7494bc897252e1d1291ec5390a7648f48584085840602129a3c6930d594d0e04c810101f14d0628485b4a66b187430f8028a6330b0c07c531786ca4bc49979311a622225a981c04d098e1162481c55f032521ae08f90a88e8742f43a193188b0b06ec2f585848e871814300886b218a1d0c8528903215a1dcc981490380b60d6c11e882b12321f9c041807f037e4cd23a1c86b0e8642b41318902a47b18ec861474390d643143a1934121751d0e02e866d041221ac8629343217e180c300932500fe431c3a187f090d71d9c85d8769215a06fc0419343217e21ac852805b247a42a2435c76721761da485681bf01061fbc468886b218e19ac1049316a68b1d1c31453438c6a430c3b687610ede42ec86290ad268306fc04187f110f6226499dc05d263548f630286010fde2344419823b059a4cea481c77321764314104866d04ae48f41a890670352198c481533f90f6245299ec91b11ba183294bc8d11225223610482568fb71f6c446490380ba15442328891112a246447d87e7100e4a5a38bc9030e2d4a5e03e8003030d1996101805b010b199494b408381060004042533786ee095a999c033089d4c6698c90bd00ba4cdc85282030cce4ca485d93030ed242b40df80830fde2344419823b0dd24ccc8605337a63242f43369337215a1dcc91e82630ed242ec83390c50ace06a42ab8b06a66f19b4104805d267a42ec0df80830fde234443590c7262f4c5c1a8933707394cf6336820900ba4c943b3876d00fe431c86290c30fe2198c37f874390f6245499e874306a24c5a99ec7b126771ba4860533988520e7299bc42b215149a621f9268a66b4c9485d5333859a42a2998c28b07b149f693e8886a63b00cc2b45319a17e42f498e9318a65f080c333823ca65b19b491e531d80ba4c9403f87ef11a2213c3f8887b11321fa448d8903265242943368767218a4bc4833923d215a1db486390c30dfe1e4c38a87170a260c5c1919023027a42a40b8842b00924c74180532b8a2614e422790b0a6530174992807f0fde234441987f110f6226410186670ece4314978823d20ce0d449945325805600cc0179324a653199c3f8887b11324c9e232854d03214c9681190b10a7210fc322845aa517080c0d383592516020a991c2cb04754c6698c876926054c8616180fea60742ec02e90c52636224448c87e726054c6698c90a50cce080c85d805d215a06fc04187f10fde21ec4688899127620cc98d8465047a08ec862854d06a20b0c85482cd21824c243d790c70856)) (q (ReplayFast.packedGroup 6 0x10c03588dd0115096648a87ef008608fc036808f0116098408090ad215219ec47288e7121e23ec426886926520b0c12c8351073a10ac86348dd827a1cc401480d10bb2230624d84ce900f1fbc02188c1214a23ac85688dd20ce201c1c448eb922a1fbc11f865b0cfe238448c882b217a419c035813d1205230648a87ef047e196c03688c104c24cdc47590c5261e419a460d0a9215a230483387ef00da082448a823f0cb619fc47088e511ce246448788fb1122213443492f1218a431c215839d06a24acc16182ff02021f6a460c7ef00da42a448a823f0cb6230433f49158fde08fc315863126e5230611f813d0cb62384473891911f6224443484650a9a064c1a893388e83072405c414f8e82053c8118915218a1d9486390c30a4208fc23a865b0d02239c47d88c10bd6161a48ac23f08ea4c7a3a0c7ef217608fc48a846b21624bec861814f0e824294811865b24124844833813b27321f4e37f855706ca1f4a904c23f2176245423590b1029e1d0485290230cb64824833813b25be4e62904c7ef008e01ac04587ef215208fc97d90c30c5e011c21f8203204619dc6f483b3218e19ec4708919105608ec1658fe1024a3e1421781c915d21bec9ac84c503a537ae10182cd24ed24560a790bb0e82429448a9023029e201c6f590c30fde48448589209047d48460238388a41318bc32d803d0a4a48426f5c771029d245683388dda62e4e62403d0a90766431c2178b488e83053c811823f0cb61fbc0368261266e431446e90bb08ea153c98d8897112a234447d88e91226201c12b835106ea245483342578fde09840369337218a082411f82570ce2430486387b10cf2180c3a048dd8fde053c130806d047e2374235938691bb053c3f7826100da4cdc862823f0cb623ac83388dd25e123ae11f865b06ea06442a6846511bb225c46888e90ee24e4245fc62f0cf10d5e2f09240829f053c85d8357218e17f42f58b0886af08fc1ab867704e122e634b862886af08fc23a865b06ae2026833855108ca225c46888e927250d5e8118357218a08fc23a865b06fe4e4c470891911224c9a1abc23f08ea1fbc2a7931b1122246445f85830a26148428f90c32162193c935414fa15a408c11f87ef06ae053a3e9c1870e8a4cfc4044523a04642b43f7823f06af11ac85892fb21860c8c11f90ad0fde11ac85892fb218618bc32d90a9218e10ac95f867a86ab00f447188e1123624644438891089a113c23285230a3212442cb88b90ab10c7693a867e829f408c9b390b1029e42b2140c00f01f10816104837f2411053e01e823f0c62196c6f590a911d6431433f88e311c2239c48d891911f6237444387d3112221a4226844f08ca16fc24885190b2e233446c887508520e741cf835506ae1cec18e814f0776081400582810c194d9e3f792fb26cd4e8e0498c04a74310a49b548eb807a08fc318865b0cfa238c48d8887089e14944755355a04637a47c281c902324d5299bc209266d22c649088b0a73f18c497e47058e0a16d40a185108a6714f4299539d847e19fc985862f217e430c97f86970fae43029cdc525089d4e663b590c4a697080c11e50bd840619749a54f19820601fa3f7c7ef215123ae3b190c28fdf3c643f788eb0a9a42f29c9c681047d42f611f848d0cb6017423281bb21794ade01781b5010123ae11f8f190fde19dc95b88eb04e608fc2468c150a9e43142a89067271f0de40c848eb80ba08fc32d848d271e408c01781b5010242f43f8931b10f643144759392a71f08fc24692f320ce01cc1ba9228a71b154423252b79e32017411f865b0fde19dc24690ad04f206fc60a855120ce4adc811802f27314ade78c823f0fde12344e889d3027a047c5518135026e01bc02492b6a603080c98048b99172245c464538b8cba4c8a9bec631247b195c33e47efa1763c6411f847900ba4e3c3b890c3272a23a446887ef271601743b590c5047e11e43b890c3272a238448c889125e2419c32d84650a9a23a446887ef105604f491e937d216201440b883a5271a064c852806f26463f829ccc0810fe221ec4758680a71f3c6485681b9271d48f602e823f08f214e491e90b126fa4b429cbc11700fd4e3e85d8f19271e08fc23c8b00a72b18bc96853378ce64cda9c9c765272319f431790c2a71f3c6411f867704e609e43b587710756431486186590c5e19ec47088e91232234444887ef271b08fc32c847900ba1194978854d20ce01cc0c9813d2717408c0179389835a02029bec03311d223443f79369823e01fa95ec7f1257a19f2970d2bd0fe142f611f8479112224643f39370922b04ec0cf818692174a2403d49018fde0bf4468884e8a6314c42da466380c64b822a5c5d10a8908fe85e866300aa152c78c806b00da01a483390a51fc2080c3338901215a1dcc3b4876f21764314861855106ca1bfc3a2891111f620c411f82cb215124062a58f19120242ec48590a89203198c2a58f1900da4294035906706b2199c02a90bd0ece1db486290c30aae1bfc3a2891111f620c491b454b8cc60154006801d0a9642f423b846d217642c43b987670eda191494b845b215a431486190230696162c0d9832312022ccc852855700e6419a485c66300da4294035937d20cd24060d98323245d23be48d88ee8cc7152c85e86630ee642ec23b84691e3242c413693248cc7) (ReplayFast.packedGroup 6 0x1e0c25a40e389ce038a3d0c7830f41084e10082128433080410c42118402084210bc201042d08ee101823a8473080c11c47b78f0a1eda3d9c7850f651e763c1879c8f3f1e0c3cf47b58f0a1ed222dc48108b5206e441881a901f220c407487391b221ca04bc8d9012d22de46c88d69147236445b487b91b2228a3eec87b0fb9214643d88508fe321ec3f847d991a21f6244bc8d1112d1ffe46887fe8f9f23f43e748a191fa228242bc91710ad21c649088708fe724843f9489d9242227243ac92d10e92176496885c918b23ec48843ef921e0fba455c90f11551fe648d87f880172464005470191fe1c0234ac8ed0d29183646f860c8b2f233c2cb48ad9192165a43cc8cb0b2d21d6462859690e723342cb4871918e165a281c8ad0a050fbe43c83ee877721d41dd486f90e20eea3fac87307751fce43783ba812f1fd404b47cf8fe6025a005c7cf00151f663ec800a8fbb1f740054f8583824d626f6c58925b937a6033932e982711dc99d4913840e4b32473c78d253d085631c8214910f110c94348698bbe4b5241ac441249105d63c48174905710fc92647ef887e48fa0a2c1c302891c2e3c6870a851b082c14647b98f161ee23dec78b0f791efe3c587be84ab082412a42538412094a24ec441093907460e081d083a707040e941d98382076211ac207046908ce1038232845f081c1174231840e08c222bc43f08ad117621f845c8d431e3c35047a98f121ea23d3c7890f4d1e963c487a4862b083418a451188861442116c20704591eb63c487ac88b310fc22c4455887e1152102c07304091f46039932c8e43107c3904523887e487211fc06100ce3f620a7c4c108b1027e1e783c907050006000814f00c23f843f7882b00d637a411f924f011e049402380431f0a42c481181c908d62e1c580935903a2304c1fd815517e100063f7814f00ce429413080611fc220ac0358835011204942918001240a3e143f7814f00ce429413090ad105637a481181af03924d4c57583bd03a100063f7814f00ce429413088350112148c85490ad00c23f8421481251f0a00042a6882b047e196c0358de91bda0d441bf837d03120904862935301fe1f440de81af013e0e6485d90230ab60c5c29a81708a47053c3f78067214a0824415806b047e11d423590bb2162148c21f853908ae49ac32588dc906b1fbc0a78067214a098485690a9105601ac11f808b008e010c02090b108d610a49aa4001905606440a780611fc21fbc83381251f0a022403390a521520984856882b0852000411f835106fa244c85d8835217e4d4c96881af11c6239c811891b11f604f444388692656431a85fc463029d419e0a78067214a1fbc41580611fc201ac045800f002203e412081928a47408c85681af0a4524562828560922720ac0a78067214a0dfc8628375215a08fc23a854f037a2d6a486c5d502e10b0603592c6847b1974101831d04790aee15d83c1058120ae8338065029d1c5e32e867c898b10ac1ce92270d05116e01e939e829f053c22d90bb26ca1fbc4159067047e37a4021813d0e2e18ac317862d0c62430c85f90b10a7e10fc0b6845d098a131c8e347179056419c09e87ef00d608fc22d90bb08ea1c5c481c65b121a48b4968482b88b642ec0d2814e88b742a422d876b218a1fbc11f88350e2e080c32d867b11c2246441592f70476419c165806b27023f82475c64b2605224620e91ce88b7053c11f90ad112211ac858935d0fde011c21f90ad0a72116c22b86170c96213490448918e2e42b40a788eb26b91c5e0a7823f0fde4294104806d0e2e11d423590bb2162011c0478261215a4d743f78047011610fc29c845b08ae192c46e9208901b20341dd88d910e91c5e852814f1226408c38b88910fde01b49b0890320cd2246860889711a223a411f865b122a19e238bc14f215a4d6c8569023122a1fbc036814f047e196c96888e112322244232854d24821c5c8625241847e196c48a92d111c2246444884650a9a1fbc03692f1258e419a38bc7172413068c8334717827a1c5a863c399062e05c2489d0a5029e08fc32d89132182225c46888e926c608fc41a8678a1831fbc40490c5047e196c23292f10a9a419c1ba81909227053c0d790ac906b1fbc11f862f0c62430c97d90b0901301b4130933684b321ec41a414f847e096485d84750cb6053c40442578b3615820a7c259217608fc23a82570fde053c32d806b027a243448c88e10d012436101882b112208f4403c46506a2180e2a6819284af1fbc852806d047e096485d84750cb6201c1309337218a153c98d889711a223a448986790fde09840369337218a180c3a2835104ad240e1ba9204900f096485d814f215a201c833823f0cb611d42a88465112e2344474820912061f5c92b92d1004e430485893490ce24e748624807a17604f4403889711a223a4481c23f08ea196c92b92d1272a4c2c3eb90b10c56430c85f90c1087e14fc34b92310e3e4a32403c7ef00da08fc23a865b08ca4c6c2a690c50e2f0dfc0c94259829e1fbc403823f08d642c421f8539249a49ac30b864b109a419c85f860f25f6430c48a865b04b2429448190ad0ed6431c86287930aae0d9437f87d30e8a04e4486923112360c5c38b4903847e196c403846b216210fc29c924d0fde49ac30b860f0c960964852884d20ce245497a90bc909b))) (q (q (ReplayFast.packedGroup 6 0x2076034808e8e6309ac022806d262114d6323823083ff07fc86a9195225614d4133826b229646740de842908ea4daa29ac1ff21aa0114047806b00d24ca484f41ffa32a14d496b8129230a07fc092820f057644ac7e2829b08de17a40348047087e20744f88c57213e1cc40d89061258e37b44268456a5af403c29a92cd230a04ac7e2809522560a6c01b81ff2652427c03580470202465403092d7233a487424f80bb0fee1ffc07e882724c618049919317011d4b5e319888308ea315690c88e325a120760bb91950ace15442378c548e6346142378b12872f168c2fb41ff83fe427c8ca8731230a06941cb473183fe427c8b8820f0a6a4654895812b1f8a0aec14d81a526922c4a2f6c12926510e5e0ff909f0a6a0e5c0929328872f138c8b8820f22563f1415d84cd0536129458a41ffa2e214d40809195225601ac99787311f8a0494095900f230a11ec2f485ed229610a40de9353103a219c0ff81c725ae0e5c83052d7807e18fc97e831f111e1f7c10b4397a5ae481418b8351072d4d4e01f863f23e6486497e844f042e41842898317257517b68b89195230a11ec03585ed21ea4d46130808e8bdb44ac2f6919d04da023a0ffc429037a07fa398d12b265e00fc31f85350202465414d92631046209c3fd921b26924bf4227844d20c2144c2528731230a071c09480b7012a403a9a4c46923294cbe1078535232a44ac0218041011241847e282bb053606c457b4535a32a44ac29a90d5265e00ac0238043008245c48308fc508d2147c14d931ea67f0724541533ba44a0e7a403c8071bd114d629a804524bd4cbe92f8534a65b144c0b8532b80be0b2c32e934e85630ac41164535a13e14d4994c1db201d4c662609184a17b46148b88645029d14d629a90bd1f894c5e13290f4a17b01a494d4535a13e465489592f3201e4c6498b826704ba09ac8a590f5233a018c85e8359106248942148534a62f4c5c03480a32256435415d829b156211a494f9170a64f011415d531f8c7e498c8f6844ea63301a4051912b011a011c022917121aa0aec14d846902322ac298bc1192255487e90f8882a62319b4323930f911a0954119889104614c0e3298232a5ff2b5c0bf8a74a5e7076c84f52ef87920af2915c6530461225691b855124562252972c633243d4b7e94f90bd00d6427a96ed29722e14b5610b80371f894b3626c900ea57f13648c252b3a432238c33d529f808e022a943c80310494a16023808ca4ef0e341c38359180149d629d817090bf18cc33f45ed8cba17b218cc7e90fce486407e821724c608ec9a583e3063209f420587f310be0da2269c05b256d1336266859d09a51f2e07e924d1bd2007c3e55023807a408a926c66700ce492607e931904754906171923f8ce2481a91dc2e3123514d60d5839c8a6314d42984fe38c623f8a91bc06527190abe38d862881370abc34d809aa46304f4918522d8ce609528fec28b0c51473e29f845ca1771a7c04dc09b051941a631b809500720a8405d91fd0899408e28f844a9fd717343d24fe3a3d63f627eec06321793f6e19f85409f970eac0c845ed8bda4312435c8e90d011f2e1a88192847f08fc3e5886b00da41a47e5922d04c23f6c7ee81a327413f6601c90ba90d71f2c11f902320d221ac7e591cf1fb23f8c5ad4fd98aae1da47f5486b84da3f647e58fdd06b23f6c0d18429167621ac5a44fe3834a1dcc7f1522f8c76113a85fc17f02fa326a811c7cb047e41a47e58fc920d23f64138823f1f961f2c4648feb217e069481150bf9f9623247f58b5b0aa2408e3b58fe29fd314e49af4fc9960205fc60a47cba0d2408c00090bf0ee641a40009023047e3f2c85f87cb252e3f2497d8fe91fba0d2c0ce832308be2cca916c08f00824a12913c8eb0df54876023864508b1483e214934ea41316942fd50238002408c2378fe2a047000411f9022a39f3f747ed84291f963f641ac9350a38f0fd40ea51ada60a1a02863c26500da0232341c2090ce22234014830f02891a0634186010d0141a626c8000806b04ec01a80950fa919e64708678a0cf14fc8e2502383b611bc8344fe5893602827efd34b0fb220ca6f5c4a5089908fe035823f0022063a3e5c4671fbd17b693a90c0847f01ac0009023047e023c13690c6847f01ac047806b0002408c6f5823f04c2431a11fc00104e2136411f8fdb1fca3f6432d90670bda1f2a7f6d0c10c6200f490747cb8ed61dc41d986811fd63fa47f688e50c5e10bc49c823d195e1cfc3e545ed8bda3fb2833c0011fc646b40d892c720cd46b60008fe30bd217f45ae50c789b23f72862c05f2715430e32e823aa18318c433e50bf88e23f9285dc4a524b542c63bf87030ef942b632584588d1f1a3c3b3876d0e1618a2852c1390fa9408e1c4806b071a000481190a4a15302fc0145023a04609946f5cdeb000142969639067035e13649d08fdaa0cf13647e45023871a1a441384fe78b9e074a7f0c4d909ae3f9a6f5c47109b23f92496c5a30a89248612c823a923719c412a49198c624b4248bcb5103c62bc2382d1d50e09244602d92e4921f11e497748ff8382471a47ec65d1bd523ee32e868091db016c91748df88ee4bca46cc0672621235e3c791ac829f10fc0a748d188ea4e52467c0572715233602d9322919710fc97f48c980ce4c5a463c067246d220e100923a896b) (ReplayFast.packedGroup 6 0x3f248ce86571132225c3f888e9272202040dc81a1035a06ec8a5909f20c2465409e9313117e469a9c8c1ff1ec64e36018803321aa45c49c5c653029d4d8e29f919511a2469a7e4c1ff1ec644ac08f8fc8a6bb19140a74fc9a6c644ac8d281ff1ec63b0475e805d1f9217b423b846d1f8a46548b8802d252e41849c387e90fce486407e930121ea01c498890d50536156c108863d063e4d729c3d29720c207fc7b18fc5005a4e060d6807a9f93469432f81ff1ec601748958fc922e219149c090f5059a135c11d918510664bb40a7807f005a3f129c0cfc922e246940ff8f6300ba4d8c7608ebd00e24c449c084d723094c460299310a70319140a78fc5225607fc7b190d5006201fc3f4921905760a6c2ad821117b218f413191a722960c7c830933980a2419a0a7c04d029d3f268d2865f03fe3d8c02e936322563afc019807f09ba135c3f487e70fda47cc90c80fd24ce4894980846521ea3f2486a863f0ab64b76227844d0b7e140425888a110f13f260ff8f6300ba11942a6825f25ba3f2484f52dd8cda01c412f888d06a23b0475e9311009e41840ff8f630fa2452c0d99338891307fc7b1848908fe4b748ca531184be4c42980c66126014d8e9b1900ea6e707fc7b1802b006200bc86a906126cf09a4323833b04654d861909360a6cb11b48b8536389be46929b0c63d042d37ae31f8deaa6bb469c3b7914aa6b712643505287910a223c92687f1020201fa0add28702b517b60ff8f630bda11b40269170a6a707fc0dc8f62a69308dc8a5909f070e0d645fe52f38c7a4bca99dc07f251208ea994c4d723494bce3b791a6a59b4e6c8d350bd836a37b63b9919498af07fc7b181a70336452c19d90608bdb07fc7b1847308da42f225ec1ff03423d8a249c4df201d0ac619c82b083ff12f40208493229607fc32d8667233a43d4136884c83ff12f4249914b03fe467462b834e83ff12f402081ff0926452c8958ded0bda005c036806921ea403c862882d01fa486447092d5230a04ac048826721aa4b3423591710982115c06e8539051e418401d8882a59b44ac6f685ed00da43d4034900f063a43122f6c4bd0082315c04544bd8bda124c8a5826121ea44ac25e909f00c609b48ce865d04ce43547e280370536220c40f80fd2646403c034823b058648644718ded25aa461409482818502022a2f6c4bd213e4b348c285ed01214b36966808f1f8a44ac023804522e2435415d829b25e54b3603492cc897b3f1425e921122e200e4035912b26f202441c490610202011486a82bb053618fc2ad88230ff64bcc8c28129201e02540e480b6a5e7138c25284cd17b512f6249914b2256099c136826121aa467487a86330cba156c40f921901fa238c862900f097a461496ac4710cf912f609493528927124c87a8667097a4b522adc0370536498a25ec1ff0c5612f486a863d0c7e156a25ec4bd233a44ac24990f5008a09ac9ac8233213e0c5c1ac92df265220c296ac4bd233a44ac24990f525aa427c1ac92df105a20c490c922526764354022826b0c8e08cc18b92f323554cee25e919d03fe4d248b892fb252e469c830832326754d2625e919d03fe00fc10b83210eda469a96ac4bd233a44ac24990f503fe019c96a900f264620b490c934922e24d6486a935b007e418410b8043027a0c5c19081710a76469a9adc03d063e085a9acc04504d60e229a4c4bd233a07fc97d92972422469c830826b0646435499dc03b042d4b5625e919d03fe44ac24990f526a64d2497d929725aa10a48d39061104a0c8c0d7933aa6a7019c035912b0116003c0158045008243547e2829b24c64926924881ea69345c409281291f8a13348c284a508ce1a4460852d580d607fc25e919d008e4bec94b92110116469c830826b024a0c8c96a90d4a5bf018c1ac934a9bdb07fc318862f0ab745c497d91a6897b124c87a865d03fe019c25e917125f6469c317855b08e246146f692f525bd37b689581011bd9156e0ff84bd22e24bec8d3862f092643d4033865d225619fc11e88e106b203f484f90c5047601ac481900f05864dfa25ec49321ea019c32e81ff0ada3afc318846b25a208f41ac909f06aa01ac481813d20c1124e9a4919d0ab607fc2b68ebf26a6097486a82010c6612f4190831f234e418497d80430a7645c40b8803f027204f484f865b08d6019496888e311c247cc3ea9267089a113c24984650b7e140429488ad916622b225ed349233a4d4c12e90d50c664d6425e9060a6b34d4c12e90d52692467431992592432238c32d867aa6a74d248ce855b00da4de4830935926a6023a9acc323063e469c86a804526ab19441195353808e01148b88c5521a94d2603681ff22563b0475e82650e6219b49bc932521aa1db4446906122e218fc01f91a706a20c9c10b8825265346ac91292f388560e622adc1ff0ab64bcc3b6919ca5e707fc2ad92fb22e20c5c0368c552652435262ac63118a9156e18b838d234e4cbc86a834b0c7a12f603681ff21aa4de4132919d0fb6010c7608ebd18aa45c429c8457269211c48c2812909ee12dc25e900f0b22156c9795349a5a2238c90c8217006e315c7e24c55807e11ac62a8216a65f01b4994c04504ba023a98bc309083a0e1293dc2fd24f61a022b2c5990ac94b5e022808e9bdb04a480784292655315e092812b257e403a426c06d011d)) (q (ReplayFast.packedGroup 6 0x16c027813d046618ac481483783fe3d8c05c806f213e068405c806f03fe3d8c41b919d08f223341aa853d21ea315c8c28fe903fe3d8c41b919d001a08cc31590678ca645c4807c033121d3fa60ff8f6308f2199c02d833b067a41848d3802f0c5e020497688e925a9315e0ff8f63017220dc8ce847906aa14f487a866700de427c02d88cf106637a462b80830fce499c0c2846490f347cc02d8203006618c43ea844f089a125c2df84e10fc221e262bc355017214f487a866703fe3d8c02d8837233a11e4467883304760b0c08080fa919f07fc7b192ed010200cc016917127163f12466c355017214f49a490f4906f0d5405c853d21ea01bc84f800d0c8e08cc18b8c57106e452c463835924a920de0068647017201bc84f823318ae02e40378773259914f6038923a891321b4116c8530659043632e9256817304340ff8f63201e015c05c917100664e8403f87e701fa08b487a866727490b4e1fa8432821b07fc7b19365017342f411690f503fe3d8c80780571d7e02e47e2810d232a4a5c29c919d0912435401882d3273601fc245931910550b4e31980310cba015c3f487e7243203f44418217119e430c9a5830307c60b44169886d106e0aa2244d0bd00a204348ca86531fd1043605c8fc5217a403c0ff8f63119a46749ae9185021a122429e48cd83fe3d8c807848d021214f629e81ff1ec606ec041453d845a43d40ff8f63201e1f9c07e853d233a233c895453d81723f14807935d257d02e685e8051045a43d480781ff1ec614f48ce865d20ce469c31780b9232a12347e440b98a7a467485e805120ce469c317822d21ea19740ff8f63201e040c04a853926be115c329849f21aa02e441688cc817307fc7b1802d0ff2486405c8217038e0c5c0b748cd919a44aa29ed0bd0c8a0d54051805126be116429e93ab0c8a42f40288459201e12dc95f53ab8dda133a97ec02f09064bf29d4c04b04614e9e21691aaa74b4c8c895539f863e084285ed0bd230a41841aa86ed273d42f683081ff1ec642f48a581b3005e403c02b810d00f61fac93c912b045a43d480782cb05fe10ac8d550bda0c242f49cfd19d273e44aa9d0d39b201d4ca63299328a73f08b487a81ff1ec600bc80780570216431441992ed08f201fa9cec6ed230942f685e912aa73707fc0848f62a17b07fc7b190bd201e08b487a81ff1ec6042c017805700f61f9c07e866726454e6631e832700f6208410b5393809e4d9a966d09f232a159c2a88b06938b0f64383c707062918268f981ff1ec600b426e87f9045e08cc1478053016e45c4318844f02ae05344e287d489bb18ac3298651259a45c2262c07306ea2232170c04f0ca20d0c11942ab809a115a116c1ff1ec6403c895810b00ae08b415582e108f24b7486a825b229613140ff8f6300ae4b7486a80530ca64d7c0ff8f630a6e14e48d390610c5e00bc0d9890e898b465443581ff1ec601fc0418031037e137486a43718c66156a1b7c65300a61172170c1ff1ec645c4242803327190b7e04e883485571a448ce422da01e44ac1aa822d233a1bb495f422d83fe3d8c0858057045a0b7c15592dd21a90aae1aa8671111a0d440ff8f630556014c027917120c2121431881b3098a46aa155c3550ce2095416181ff1ec606e40ff82ab1ec50b7e0ff8f6300e6427c23c81a710d6020a155c4790cb6020c3f592ed24f223a417e867d051e18ac118422d83fe3d8c08583550ce2015c7608ebd22960aac129888d05c20b7c00c800d25ba435411683d906660c5430982328557452c0ff8f6302160d5402b8ec11d7a0dd41b8836f213e0aac16f83d9272600ac9cc90d50096014c0278fc522e2418404a84850c6204ec03f87e925da1f5447486090cf94e660ff92dd1ec54e4e8a581ff1ec6042c116538d90d601fa158d27905f908b60ff8f6300ae4b7486a82b106723f14116828f27194b7632d847925b90aae1b7837106aa19c40ff8f6300ae095400b800d08f2196c15590d525bb00c4319931285573b0475e92dd051e4e347e282b105554e3632d81ff1ec611e401680951e321fa497687f911d202ec860867d093e45c43158458a5bb08b411883390c224af614683d8a3d71a7c14651a580660202435d2ed10d53f2695e8f19805a015c78c43559f9207fc7b1805d25ba07fc7b183551f8a00b408a807e9f934b748d28fc923d64672994c05326bd4c4e95e807ea5bb07fc7b18fc908f246721aacfc9233a07fc7b1847906a9056e0ad8216a54704848c2523d83fe06b47b151eba5da23a43eb44dd84b6452a249c11f22550aae15583d886ab46941aa84df09ae403c093918486ab07fc7b1805d234a3f248ce86571d7e124c015804d009245c483086310cfa3fb4474851f25da0d540cd80808927469424981ff1ec64ca48c2938d234a07fc7b1805d1f92467432b931309ba1194994918501463afc8f59061035a02043f491f324324b748b884c125464ae414783ff1106075486a85d50ca611728f5d1a51f92467432b81ff1ec60174989846509ba4ca40518ebf247a419c8b8863123d64b7631892dca47b46940ff8f6300ba3f248ce8657262613742329329234e18bc91e91950376243a91ecfc9233a469c317918501463afc91e88e323e64b748b884c1272314e4415523d9f9246748d3862f247a4692989d329230a07fc7b1805d234a) (q (ReplayFast.packedGroup 6 0x499c9318de908ca0a64148836306be060c3fa87d5092e1f3a18cc0b903fe3d8c41b81431d820514249912b10be3f1404c820f00120d5413780710c11025e89580b906321f9c07e8c5700de05140a184931d8220dc0ff8f6310be025c7e24145828a4184249863f0c7a45c499c91a68633050c8958ec1106e07fc9b48f62828b124c76088370d3e00240ff8f631d7e17b4488914b04c643d433381451fd20c649c44fe99222452c24992f30d3d0516004869f1222452c13190f50cce17b4760883703fe05147b149118bda124c760883703fe3d8c18f81b301021fb491293a7073d17b62498ec10d3e07fc7b18477232a1dcc3b691ab2296469c18f81b326c22094912842d073d124e41b869f001207fc7b190d504d2452c895906720c206cc24985ed08da11dc7e29171232a045c9c387ed0eda48948d591a708560c8c1cf44938d3e002486a8269229607fc7b1906720c206cc05c825f21ea199c7608837092624443f382c301fa499c7f4506781721a7c004825f21ea199c134914b1d8220dc0ff8f6320ce45c423684930fce03f49338c571fd337a4463846506a23fa484f506781721a7c004825f21ea199c134914b1d8220dc0ff8f63252e465423b81bf0926236448887e7213e0b0c07e92671bd211941a88fe98a9a065a760c0b90d3e00240ff8f63005600c4019802f005a4dcc86a917120c23f148a5820704be10fc94b80990bda43d48ca88d9213e37b603791bc98af20dc05c835505860b8c87a88cf8cce08ea42fc55b022e49fa41bc1ff00ba3d8a34fc1ff1ec6017434f4315827e0c5234fc69f21aa46740ff8f6310be00ac019802f22e2418432988371bda4d7a41bd19d0cb607fc7b1847910be00ac0199171005e41840168fc518ae119434f90d511c223a407e92ed106e233a62bc1ff1ec6467423c865b112e23a462b4ded8a724d8a62bc69f21aa194c8ce88bf234e0d0c29f836f046a035c0b748cf919e4a8c04148cda3d60f62437c0712481217e8ce81ff1ec611e424992ed11d207fc42f8f62832f01bc9bf819690bf11e434048378a9a1a7c86a800903fe3d8c41b885f213e21bc12d8c5690df43d46f4835124523fa242fc00903fe3d8c0d38181229637a412d90f4906f02e4038806f21ea427c0c08de8892707fc7b1849300fd201e0a0816a8d3f002405c81ff041e1a7c03882728d3f467434f8fc503fe3d8c02e8479225600c408b927f06e11a7e0ff8f6300ba083c8ce800901720d5404c827305c603e408092dc8c130b8c07f44dd822a020a1b9c2db10861fd2172c65d10bd0b8603f92ed11d24b4204bc09901fd00260a1800921aa0b848ce912b2356025c31e91a70ede452c21593a2812f0d54170919d225602e429e90f50cce07fc7b1805b0286002486a803105ca4614091807f0fce03f411d82c50592499c2328de90fd2486426a820301ca3afc94082170ab60a64178830310de0eec6028861012e024c005838d03060da2172c6ed06a90b861aa80b90a7a43d4333800921aa18cc172918505c2002486a8633028607fc7b1803106aa02e429e90f500b619f489588e311c2486407e926305e6430a172c0b9001243541aa853d21ea07fc7b1805b02424b72170c14303fe3d8c00490d500620d5405c853d21ea016c551807f024e1fa48958fc52432156a0a1c1ff1ec611e48ce835503fe3d8c239939c80130d540ff8f63001211e4239939d2339002641b8355017214f487a81ff1ec63b0475e8009233a191c1709061005e13740a182e5213e1a7c199833d0672469c3048231100e12f48b8843f25320f641b9818c900f07fc7b1802f00b6223c3f893888c1307fc7b1802f00b602e400780530c1245c234fc4dd03fe3d8c1709061005e00248ce8647106e0d5405c853d21ea016c119800f00a645c43b791a70c134a1c25e42e589ba07fc7b182e120c200bc004919d06aa02e429e90f50cce016c0a2c19b01021f9c93392371bd9050e26e81ff1ec60b84830802f0012467432383550cd202e429e90f5106e081c02d8ec11d7a00441198333067a0ce48d38143213e05140cd850901021fa48f984bd26be45c20a1c027003e050c38586290d3e0f6417280fe89bb07fc7b182e120c200bc1aa80b90a7a43d43338837229606cc48882c326fe0d5405c853d21ea199c0ff8f6300b60b84830802f229606cc04087e724ce11942a680fd1bd20d444668837032512f6292922e85c300248ce8355106e07fc7b180b90a7a43d402d804f26ce452c466813d05c21f9c9a990bd01010b8609e8355017214f487a866703fe3d8c02d80fd24ce201a004c1ff1ec612f491d800920c2013c170833b234e08cc3179066801348ec25e8355017214f487a866703fe3d8c02d802f01021fa43f380fd24ce08ec23282c300120cf48d3862f121d00260ff8f63005e47cc26e883706aa02e429e90f500b603943668ebf0466003c029804b01f245c47e281010c62113c7ec86090a02002443c523b897a0d5405c853d21ea199c41b81ff1ec6016c466923b20c200bc04089110fce0b0c07e92671bd211941a8854d241603fc05c523b906e02e40ff8f6305c204f48d3862f121e42f6019802d22e23f1404c9222897b07fc7b184bd18af06e48a544bd83fe3d8c25e833b035a418225ec4bd213e315c7f4d23d20c1315e41b81ff1ec60d5405c853d21ea) (ReplayFast.packedGroup 6 0x2b240ff80d1195616fc0ea81470e1a1714622872919660fac9d7892311664f846578c818b1a171a065c9371692079c56493db16ba13ec38689371692079c56491e327b62d742e793e3195e320465991e5277e1c9c9e080d1028e32b465a8cab0a0215cc3c285bf0195320649b93db16ba17146228c8107c62d240f393df15914f8e2ee858d0bed4f8628085730a514f7e38685c70ada163c2c6876d195a32bc37d81550b8214043518bc90f414f762c785fca7b707ac0f88b4896bb32c40f48b5ca77f176c9df451987be0bc428c53d98bb64f5e20187a8a7ab22cc29653d389f213329d6c5db27594f463288234a79f1084177c74f0bc21ef2175c2ef07920baa9e6c5bb247a12d228cc27d055112ce24888750a3212ca9e5c50110e94f1637093c4a79312a489c53c78482027c17453c588421efa9e1c0d123c94f062e69376a77f100c0ea538981de4b4e36a82daa54703440e950a38e7e428a8e0c5cd23e946e636a91c10f6d426e1fb85cd25461ea280fc3f723e92c8620a873f1641306613e80ef05b52ff684d81db20152f269c48922976710543da48478c9a08c2407c2db108e13821f4c3e91f8a1c4c4078929275d2cee0a087090a212c860c287b723720772580c3af086d29d63a887bc926f024c49b83f507e22c041fb83a916422cec5758b5f03ca07845ae8a750b8e16342c7877103222d6c5ac816f030a1c4c9694b3b96422c040f381df03d605f45468bc71792171c2c6858f0ee206440b78bc502aa1c4c80f4b219676077c5d94b01965e077c5d54937926e07ac04983b3160124de590893701260ecc60b4937a37a427c2e2809308724dd41d783b3080a2a8c27d85c70b1a1dcc37c86cd17b22fc460c8bfd17ce305413e83e3126d4ef640c8844964346f484f85c50202079c0f08b1316422cec5ae8aeb01ce0bcc2e790d501f62d6c0c881851f9d4eee27a85cb26ed202e2e4880aa773090417453b78ca219343d651f181a247c29dac6bf02e94ece1fb9374a763174c1fb90bca75f1a9c2e187a0a75b100c8fa53ab8b8612d21dcc3b905220caa9d3c71325f14e9637092d8a7471a4413c53a1892212c29cec5cf0bbe4e6e27d85faa71322cc2945387849a4b229bfc6bd0d6618a29b9c58f0b8d20de27b88368f3b0f9c389879c8ab322ec2ac536b8a02032e29488af092221d2060c0cb018149be200926e818303040145369843609ba9b3c5a5099d4d9626593638c964d7a9a9c177070d244648884aaa693124425553198bbe17e297cc3e7234e1e72969c157203d47ae2e781d4958f1b8421082e900e20bb22e2c5c5158e2d248f5922ea59b0ffc96951eba3d6171456392cd25a6478a979c24d01e60b9a969c5cf0d3d4b365a481f116b94afe3268232a547106c2ef84370eca1ef2943c3f326e94a061f9909ea4ff14142b15275819e47922e3c4fb0bf907362e381cca4ab12442704ad980d203fa2e2c3f3158e4dd45b084150b8a29d40f081ef15d62d748d785cf16ae10e420c841701d212442748b2116761b5427088a9103607740c290d516b517161f98ac715b2024c27d84390bfa0f2462b923b16ae033c57585c524aa2d7c937c5cd24c31b048fa525587e610e420b8b3b0792024c92a858f16b149561c683f3075e07345974ad987e62d740f28aeb019e074456c8438a47b249c45b85ee95b30fcc21283c9057a0adc35e804f26d60cec92a4ac783d2077c0f591eb158e2b6491e8bc7019e0744049843907920af415b86bd0676013c92ac3b3046548f604984fb08720f2491d80cf01260ecc5c3523b826604dc15b80691fab099c96b4c578d86034c15e4add81de077256cd1e32476173c6584ac783ce077c54681eb15b247ac2e791af15aa07a45648fd526ea2b7420a85fb0872138c20c841709222aec56380ef0daa05f462b51c3a38613827eac5df0bba2b7497f8ad7237a2b1c0c8873f0872106407d8abb01de1b547e993091fa948ee8f591e30d3e48bc5a481e7159148be0f681e914e947ae1f983ff23c749840f181df16911fd696982a685b31fd442182d8926f1e1439f8303126d46f620b83a9086d46d61fb909e8aab03bc3c286d509c2229445487e110e2206c49981dd0aaa1eda3f1c4912339073618183e70e26055c196885b10ae1f8c49181cd0f42028c35182bca3571b543da4c5798ae13828d3d1e3065946763da88a709c146561e782b8a30b0f2415c51718bbe3d8a8a5c16903a944ae1d78092a1eb1ca43d444af816a12ba86ac5dd0b1a17e285ec7270f5124de49b87b6a13f106421c506788320bb2830c5cf238d3fa639f87b29d7f0c0c436480b8bba3afa257c4471f8a202c2574fc587c616fc05a815703993d8e2c78ec18b9217e275fc5890bf1315e8e181dc84a719b41294847908e22a2405c8a1101522ee45d8934922321ec4934837893a16d2403c6a7096a02d43e7c925114212c234fc0cf03ad17b62a28541092f01448564493809e201a1d0c1c920810d8e20b83a123690d561d480928633090417342998b9e47ba0ffc5cf03ad051602d84770cce02049378464828718fc2ad40b98c8e0114118405780ae042c03d4097827a012493a400980121a7c04b866721ea098c18c4097828a050c2498ec1017220dc34f800901ca07fc7b18ebf012e427c895885f0632098c87a92f904021fa43f3921901fa))))) (q (q (q (ReplayFast.packedGroup 6 0x268a4fac65f0072097412f8d111d4a045c236805d27ed267e25083c307aa0af40e185a9079616840e2940127d64f7c4fa8ce105d20824014843f245e4fd44cf8d4f27c635246ac87bf23ea28044fe87b10f2635543b08d52933f07044cf80af129213ec0f289faa45f4f7c6a6922f1be133869ef81c3038a4f94a038ce11d6a37c41668e0f041200a4917d22f27da3a92670d3e5038a03fc0e181c51ace0824014843f19c1501e9f281c51a9e501616780ff1a494f7ea0293df1a994faea0084a107860f5415e85b303860f2c2d081c509a210fc014820905d2500c6b393e5280a4fac6a6540585360a846f84d679ace0b3c1658e129acf16cc2d485a10b5e359c1668d80a807071407f540189420f0c1ea82bd0b66070c1e585a1038a38c469b8e331bc6500415284d1087e00a410482e91bf64f9416a80ff1ad512861e183d5057a16cc0e185a1038a12847188d3727f6378ca0084d1087e00a41048dfb042a207c333806701fa08ec16180ff01de35aaa00cde3054a070c0e289f50952388421f80290c2e11629fdcd371c620f0c1ea82bd0b66070c2d081c5040e488c509802909a238842548a4908d611b4716826b19f14fae6998d251a620b2c14e93e49427070c0e293fa894312841e183d5057a4fac2d981c30b4207144fb829d054234c410392230052134469f8a1327ea350c9ffc4671491284e15081c503860a7469892231a7e16842d984d11a660f541e593fd05ce349450982cb0d4e28329fec0670cce27a4672803308da4cea509cd3307aa0f0c1e585a105ce349416591f514254cee0e280ff23ce0b0c080933aa7f708c41038615005127de1e183d5057a4fca4fac1c3038a27d44fb8028a7eb4fd425384a31a7d4fd66a184a91cb94fce0e181c1038a26764ce8029133e077c4b7499d838226740ef896c99c327dc0778d71095234924f4c12923cd12861e183d5057a4fac2d981c30b4207146a68e0f094200a410386171be233847348459099e27a4416921906e24fca670ce0f040e37c46a68143103e03f44f4c1c50cce019c4f444a187860f5415e93eb1c1e353436681c5087e39a401c866700ce12846f8829b0c7e498c670881e8943383c0338667087e39a401c8615038a08c411a84a11d4a09ac688811708da01fc3f38ce181fa27a6991823b264235fa250ce0f00ce199c21f8e69007233841ea81c1079611ac31893f527f6486c44b844f089a3f6423285bf0942140443888a509c2039416582e7134602d44f453fb80ce199c0e2883311d2431411d92d51afe0b0c74193f9825203d29fac43f1cd211ac33b8e0f00ce00e46888277022e0cec19e807f1b4e3ae43f491f309794fae2d981c30b4207141048029087e185426893eb1a9a39a401c93f51be208c412e825f1a223a9408b848500ba196c9fbc63126254fd621f8e69053627dc2528e83245e4fce3768ea4a7db10fc734863f053600e44df82651a2211b49f6522f887e48bc73453eb8b4216cc21f84d127d20a7431c89f727d634fc01f93f31a92487e32d846b243d4fce2d085b3087e134414e89f727d634fc25193f18dda350a9f5c43f006e12a42538e5d27d64fbe3768e64a7db017442f53eb853a18e432d92b311054fa630a843f27d20a844fb84a91bce08c412e825f1a02399423c89f2a7d3070c0e08d3f1a6218dc118825b04ba097c69d8ce51a9200cc242805d0cb619f447188e923e64bb422780810a2606cc0b68d28a7c70f0c1ea82bd1a9a34dc6a793e327cf353c6a6862d07860f5415e8d3703860f2c0e28d3305d20b349f2829d1a62488c69f806708d623f29f2c1c3038a27a44f38028a7c718b40e181c5041200a421f8d3f1fda48bc9efc29d1a613fb60e281c3244634fc32b82091fda00a430a823108d6137c12e867d1a4a3394474803300ba4bb403f93d78202479a7f6c1c50386488c69f802b008a013c6728d29090a3fb433e852511d2354c976865127ae06cc69d825b23c54f5e0e2808300ae040407b8d24a45f11ac4f951e3867a08ba656c6b10d7618a25b0c4030bb64f5c8fa871b0e652d7e8f28049277d2d6e1a193d096af0a241764937887e110426448738b764e82399c6b90d5e18a2391c7230e6618a22e2c27d01d60bcc20986d5237d12d60f28a8a896745542368f4c87bf175425940cb926e4f6c5ae80cb245e4dcc1ef44b38e4e4f5a1efc0cb03d224dc8f18873277e2d7c91793db16ba3f9c0688b570b8a2c4c1ef8b590b9e07541fd8b2f0e264ebc49288a1123a1a9c2e18783014612cc25a48af84820baa439c147019607a45ac922f126e478c9ed8b5d195a12d606581e9245e24dc8f193db16ba173c5ab84910b8a2c4c86a8b5b0a0213ec2df85cf0bf617f42ef856d16c21e144398875124e22bc294870d27ae2d7c3e284b4995b173c27b80d10bf632ae2d28cac819724dc8f193db16ba173c5a481e71592032c65584f701a23f9c657c5fb0bfa16942c78cad899e132c02893629167170438987a124da4f82065c9370b8a4f6c5ae91e30b9e2d240f38ac9019622cc65a93d7195e4dcc6564caf988a32cc35385c3092210543c28b4921aa32bc0bf850110e221d4409889b03ba039426c84b1014613ec09953c1810e04d2459c93727b62d742ef8b4903ce2b248f185cf2735032e49b91e301960fec9ed8b5d0b9e452c6568b4903ce) (ReplayFast.packedGroup 6 0x34fc976805100f606b4694460980ae128401581170c12017446b82e11af6500c16182e31c16199c11d933b105a11b490c8e65042a014c6f742e180ba18b423c82e091af017408b82a1005602546ac88d71cca014c0288def1b46080410a881f1046209c00587fb25da02dc0a4807a91af045c23688d69ab318b423c8ce18cb63f2262fc48518a12f6e41392ed09b923d609b8ab28c13045c1508057094200ac1e183d5057a16cc0e085a107a2182410782010c72156c40f882725da23d45ed84cf00ba217c03d846d08e639747448051069a36741938b93187202a40a4800a97b71bb402b48f58c72156c41187fb022e0a8401588f50176001c42f86ed0eda280623984771cf523d647a8051094e127c31c855b104e4bb43f785370dda367473d81b508ee1372304c057022e0a84250802b07860f5415e85b3038616840e2860914022f6c911804f044209a42688c5d18be12a47218e011b3206cc02d807b0fce03f404287611ce5317e0e08b9b187216842d78c5f02ae31643b6854298bf36643b68c510906368262ec5a10b6613441e181c10b5e1eb42a488f518722e6c62e8c590e26055c6d64bdb854201dc1e183d5057a16842d7826f0ede1eb46fa8bdb093e12a46f3877300a215143f74bdb8dda16cc2d084cf18be3172500c2a100ae0f0c1ea82bd0b66168450086ed099e00042538bda98bf1e4c6fb4a018542015c1e183d5057a16cc0e185a1038a488c2688a009877149462c4a0197b623d637693f48cc310ac5eb4609822e0a8403b805707860f5415e86090a7a2a6437681308c13015c12f8661038a1822330c057022e0a8403b86ed0cc1235e25490688cc30f0c1ea82bd0b66168426781310002129c559458591ea486c22644518a4a0c9c61d405787aa0f2c02b82ed058612841e182bd038a1144330802b0b0a235c6728047008a34fc9ef8d310c6e0bf4931899fa432212a46bc2a105fa212c4779219268e0854427c84f00a6011c679484f9a0201146f345858b6616846a78d150542011c2688e6d09522f6c0448ab288a30f541e5805705d20b0c250802b0b0a4f7c228863924c6208c93c82fd07aa0f2c9eb82ec8b0b0f541e5805705d20bb425083c3057a16cc0e185a1038a488c26885850cc3040407b4585809e07140e19223058600ac02e85850cc2235c15082fd1096213c47792ed268e01ec6cc819b0366370c721837525d1235e2368d3e8cc307140e1922300fe1fa43f591f324f20bf41508d3f1a5218dc97e84bd1a8a354c7f6876d1a9116161618d4f1cda0a842548bdb04be3a9c242927a88a300ac9ef8d311be6045c17e884b109e23bc97693471bce01446c68d5d038606cc0cd8de51b6a0dd40c6405789420f0c1ea82bd133e4f7c02b84510b0a235c6798117140219846f04a01933e114446b858519e6045c1e183d5057a128402b93df0056280462f920719c2098c6f28d590fd649e421483009ab3045c0158d59245f017403f4d59822e00ac6ac8d5d80ba01ea6acc1b31b1a01442368de699c300ac679811704f237bc1ba8db500b2338403f807b090a066c6f380511b19338632b862d25da23a46704c5f8caa19b46f7805d0c5a11e49894a01838a2f4c16780ff1ac9235e2c2845107860f5415e84a1133e015c9ef81c5042a208c93c8a0111ae03fc67348d78b0a0f0c1ea82bd0942267c02b93df042a208c478927914024d1c22881c511ae03fc6b848d7822e4f7c2508051038a03fc1e183d5057a07046ae812d267d161622883c307aa0af4250899f00ae4f7c2d085a90b6616bc46b802b1a62339431c9263103e03f462f85851a66016c98045858d2634c431c802b24c64864471881f0402004c00a8d591a9219b432f88db0dfa16126acc65719c311e433e4c5f87860f5415e81c5280a2f4a228c3c307aa0af4250899f00ae4f7c2288d310c72011c349802b0382498c41188f124f21ab49fa8c311a4a0b3c5c881e105f930c60e293f888a316842d984a1008e13441e183d5057a267c02b869327be07142288639042a208c4789279268e1ab49fa8a0127f235c2500c2cf020e0bf2228c047038a379c2548c3117b60b3c04480f51ac9015e9ef8df30c72353c0158215104e4bb490d8451008e014468a8da90b6616a42d085af038a06b402b89fd81fe3602228cd4f005616cc0e085a109a239b42548b9b089a11442368d15008636a40a98b14933f12841e183d5057a16cc0e181c10b420714911804f09a2267c7368d4f1b5212a415089f783922e6a4fac66d04a9267e2d085b3038a070c91184d1094201141e183d5057a27d44cf81c5054227dc2548c3113fa03fc6b349fd986216a41e582550ce61f0436a8c5e93ef0a8468089f71c0209543368e6508f22f624fbc2cd17a527d60278045038a070c911802b0442267c15089f51a02366408b89f71c021986166866100b627ee17e9273047527de0e281c32446096c12f8e431cca06cc32b847926164b8426e49f5854207042548637268e30c45cd8c3911ea0b3490d844d08a2055c6c78ceb04be12146d1499f838a03fc26f8d2489430f0c1ea82bd0b66070c1e585a1038a12844cf8207041e488c50993fb005213444fb89f505424fa46a78d3f1a664f9c17482cd1a9209ac672846d141127d62d085b309a20f540e083cb1a9a3ad473489f505d2383c1668a0d016a)) (q (ReplayFast.packedGroup 6 0x27dc71b8dfb0caa195c71d86490e06082445c8e328903070c0e29223110a378c0148633041219fc32e8dfa88b708bc716811b000e032c2408893142d067e0e0896703c625e2031c11b0386018c0c7818d06f216bc2b685a90ac1018e08d81c3038a36f422d819f087e018c01482091bf5067e2b681c30b4216bc0e28e21162a364c2a1851f033e26144c18028962b070c0e085a10b5e05b47ed816a80c736f41178e2d0cba001c08d845b142e34dc1ea81c30786071421f922300520adc6f1803700c6080c0e0897b135627c4053817902fa3f7a50bc481090e237e71088291c49116e08d822f08b5224e0238e2088b736f42b68e2d0b5216bc32d8475246e158c44991f308b6237c67c445b808e010c710845b1b25046e1178e2d0236032c50b847919f1285e023846b1c4127de32c867e91af089c15b488580a601446f192591b25046e7148007023620a4710822f1c5a213e23580ca9053192c410c4bf08b1046e1178e2d1a6e001c0e181c51c4a046c01482070412378c6fd80370c66197441084710cfa238c90c821726c614e429b8d93064e38da410ce251a6e388423e8fe2823738941178e2d1a6e16cc0e085a1087e388426584a5135e3f6444488ab094a11f408d81e509e51fee25293fe8fef01740df80808fb30d6c50b47ad8386071499a47419ad6137c719460989be35aa292c4670195128630c86ca88c71bbc003422f800e1ba471984d70dde389205bc4d71c49029671284d91ad5015e2a78144800f0f0c1ea82bd0942015c7188d37000e3884117805300a2364c023802b08c638b46f18215104e4bb4152820119f2070402e8479016e01fc5cc8149014a1f62231c0531a6e01441e183d5057a378c71882a51b260f0c2d083d10eda1eb471b834d1c7e0c9c3c98c3c845f011c67c8e2908ee08ba228c82100f508be0238cf900a2364c71481b500a6378c05bcbdb0429001e02b8d371c6212841e183d5057a16cc2d084450c6e12a426880b7054a378c022804f19f2364c0038e29090606d497e888f0fe21372003c04f1b26011467c8445005607042d085af08a211b422688851112223c07e87fb0fe2118c11786511c6e15242928c8f179602b40a8800688c7013c6c9804519f213740cd81b31b7a3874974825b06a237a46fd4451808a33e402783c307a211442428e2d0ee6118c1a44451809e364c0228cf900561134444888f0ff61fc42288115000f01f4003874088a3013c6c98045035a33e205bc5a10b66111426880571a6e38c425484a107860f5415e80b7008a013c67c8d9308a238740d98b1488c7120c3b68e2888a3114432891e304d2317c71644519b2611142d085af1c6e152461d40b78b4216cc22284d100ae34dc71884a9094200ac1e183d5057a02dc67c8de3095218dc10a8827243611b422640b783822e6c02181c91b25015e25083c307aa0af42d985a100ae353422884d11cd2118c688804527be02dc6bf89e91d060866252846718a1052e5588b99015e314205bc0451be218fc10080431b4e00ac0e08095020e01840e480b70fee1ffc571800b104e052c10c446380ae0f0c1ea82bd094211447348d4d0056045c2318df1009e18247528829090a071402e865b00fe4bb407f933b11d2383c9be82e31d6920a602b83c307aa0af425084511cd200ac6a684631be2013c3048ea5090a18c46708d7e8c1339a42368e691b4e18243f491f3097a3ae43b68da71cd207042d085af1d32150c811851f18a602d45e24609822e48ba231c1170286209c976805d08da01fa228cd4d0056014c023805127be37c46888da7022e1144015805d2701118602c819b00f511466a687e92432498c1b8939f0c7a3a94727876f1d71015e25083c307aa0af402b860908c611842d08047008616cc2688451054220a425488d7188e3682414c5af0b42011c02185430542213c730882927ea314462c857f162920a69f786390cb611d4414446188c60f0c1ea82bd0942015c30484511a1227dc23084a9109e18e410a921911c61bb4686865b08ea19f2230c60900ae12841e183d5057a11442318d09054200ac0e28c47109e085441187fb0176339c23080f68177025408380ba988f16cc2d0844508d2134462849f785420f0c1ea82bd0b6616842678d05094e047447a44638c120f0c1ea82bd0942015c22882a10b6616842318445095213440e08b9b07860f2c0f18439188d118e1e183d5057a128402b860913ee114415081c1109e34040288ceb023207245418461819604b4a0182c305c6118c2308cf50476220410a49f788a20a840e08047008627dc6cc811903922a0c0448b7e93ef16842d9804709a2010c02282a10952235c25485a10b6613441e183d118a211ac6d1876d069a317246bc1c113ed114601585b30b42339402380450086134469f93df1a62235c6a484510dda4fd43b68d291a7e16842d78d450a86147c62c44519a5234c469f83c30b420f442d78d53069a152422848d78c6e487a304c60900ae128401588d71a4a042c1708d491aba11cc9f84d5d8056042c1708d4900ba01fc3f491f3243236b469886391ab936b601581c3038a488c0278d3f1a5218dc97e84bd1a8a1db46a948d78056235c6a184731ab135769ef92631a61356602e81c501fe0b8c69986672675235e9eb805d0056500c16182e31a66199c11d93fd1066) (ReplayFast.packedGroup 6 0xf0c0a682b7014e002c03180070b42180448084cb0896129442f829b18a124061e583d505ce18040e181c5008e00a44f8829b10bf13646b2460183860714233844b008e00a430086e91ace279c14d8fe0815312041e183d5029a0adc053800b00c6001c05482e51b6a217c06584711127119c732488395aa2a3405a8ab090bf070c0e280470052180406547fb83be2662300c3c307a211c423793631bde3a5429b853905363aac6d1834d064e27aa172c3d507963682054cd331a620b940548d4885cb199c03381c508e20b9447080fd264208ea240c3c3029a029c03180070b520f2c2d0843f090234fc6998d3108ce019c333803f09ae353c3748d492182238c47091f3243203f492d888304760bc427384390bf628fa240c3c307aa053415b85b30b4210fc2658015014e018c9f987fb08a30a6c6f3444b89b235c217fc4d91a49053605381c50386488c2d985a10996002c0318007029a149469f419f931e077c4db414d838a070c10380450052488c32687fb008a07040a6826704660cec6cc81c9133505361e181c1079610cc72184291352077c0cf40a79a86018c08c80a70016070c0e081c505fe081c9118045005239740a6899b03be25aa17fcd430016018c1ea81c3078607040e282b700020a6c4ce81c1008602246ce81c916fd084617e82ff1d220a3c14d842b0002391c022826714250536135884f1cfd029e8f38e051a86002c03183d503860f0c1e581c505ce35dc165894d129600a402282b700020a6c556400b87aa0f2c0e2800b014e0534742821105d203fc26f8d768423002c0538d0500ba27f403188931a862c5422583d503860f0c0e2820904220adc000829b0c02098c7238451090200a421f8e5d08da317a240c05d090201442368e5c88a3391c6ce8c5d08a24e7a300c001053608240e185a90b5e07144df80290c021f4499b856b1b8e3a342ab8bdc8c03000414d805d07860f44723848114021db4744834706422f52240c29b00fe217c3f4863f243239749cf8dac8423018c0058b15089619b40a683d50796097c12a848105d9029e4a389fd014e018c58a800b0896001c27289010422129430087d49203029c4a389fd09ca018c0058893162a112c00381c3038a488c37487d50b6616a42d085af038a017426b84d91be6360414d80ff00fe0b0c48049fd8386071462392231b25029e0538947829a135c68a414d80c6001c58a800b0dd2112a053c47300c6002c58a844b014e05323eac4d71a9d180626c8d591a49053600380a989ae378a053c063162a002c2258007005a053405480a704231ba430240a7814e05341e183d5041e0adc5ec8c51087e0f0c1ea820f056e018c0058893038607141088029026e251a108c3c307aa083c15b80630016224c0e0805108a62ac45cc8c53026200b40e2805d09ae217c03f86010fd2486410880ff2676055c6c78da9048249020a6c06300162c5422580070faa135c0a647f99cda27f46b847d580ba002c0e281c32446029c016806311262c54225800700fe135c3f487eb0ff249e405d8a4704be1f52523c5b3001616842658063038a2a949c1813093fb14f470047d58dd216cc1ea85a9079616842d781c505d227f2302c4d71cd9029e3ea87e900c60a6c0058007162a112c02e84d7014e05363748df2814f135c8f9828f005a16cc0e181c10b5216842d781c52446132c3748e6d089a1804302863b1d8a13645ad8d811b524cec709825f1712029c0a647d580ba018c016800b112601fa225c5b3038607042d081c51a92343473f802d112611cc02e8df519120a6c6f782072446132c7328bc3148e29240538029009e368c0a687e900fd05368f987d5029a112a644cd491a1a39fc4498df500ba11cc01685b3038607042d081c51c3a37bc1039223099639945e18c51149200a402782271b4632240a8815700fa49f42254e1d9bea0174239802d038a135c03f885f1d4e1fa430087f9017635ec99d80ff05c6382a6fac05d08e600b40e181c5094a39949118def053601fc3f5927909b24e0c6bd40a988fe02a26f5c71b0e15378e3748d4e9bc301fc94493009b6b1ba40034dad80a2367262ecd9d0366391a485c05b12164c02054c14323da37aa005cb1508c634340318d49022e317400383d503860f0c1e581c500ba02a416182e9041236b421f864b244612fc01482b71bde014414d8da3001622e474a847712024ada6d6cd0d1cca30e623680ca8293070c0e0804f067605aa054cb1508c6317475381c509be03fc6bd400b9b4637bc14d820100ba045c01683c303820f44755834d0c7a0c9c9cc855b18722e4c0a4881f0152002a6d0c2e92805364e01680331a7d35766708d45989a07945cb4ce1885210bc72c4c5f8c7e217a62ec6eb000d316623b846d1cc1311e018802d1a612d6e0278b5a987701749388c12962b001c58a86eb01962f6c2388d0497b711e4065446188c2367258ac0cb08f22c540318ce51a2a33cc32b863325660dc258ac0cb038607149118479142f11ac68048fd89be35c245cc53708a9224e09181171a852216698856980ba4b72240c13723cd116e68a84d71a0908be03388fc82370174232410d8d2e4a32031c0071a6e08bc716811b00c6387422d8cf9005a12340df84dd0fd24bb48f9921911d2043421f8e210cb6495a086c4811c4218c42b4810d24ae))) (q (q (ReplayFast.packedGroup 6 0x21dc690829f03960c94213879507dd08460a68d0519f2339401b85b307aa0f0c2d082bd1a22133c15084a711e9053600580bb19ce01c467a8cf9006e33940a282cd1a2a0b0c68683d507860f2c07d86eb057a344415080cb142e13e469084390a4610bc1398bd6828b339c0388cf519f23434333806f19de0154006823b105e20cc93c8897028a34440a68277042203cc2288463246e1dac684446388e2285c4148d0488a333bc67a85a907960f442d78d1d071615ac2ab836518d50846673807119ea0154333823b105e49e40a28d11105a48641b88cf30c9a01bc677800d038208441478235067633ac0e4819914d10846673807119ea015433389fa829b01c467a80550cce08ec4179279028a344400681c101520be40a680f303c62a020a6c1c103c62e020a2c2a105f902a614780a88177002c0a28073017505160728cf907aa0f2c67a82e7059600dc0e0812d0ff102ee0ed8cee81530a6c4238cf2814f1d3c2b04063835215440a24037801600dc69b8115020a33e40348d6a806f047c08c810f19ca01a4692400b800e08443618211000e002c05382ff0152018c0e183cb038a00dc103864d008a09ac11a8029017646dc0a6811908c5053651782f713e502ee1e591b709f207044a181e312a900de10880070016029c17f80a900c6195c08c80370176032c031829b000e029c23586ef1bdd02ee0e181c1038a02ec044899c81770704302403780c6046424f80070016029c17f80a91bce11444f4803707aa0f2c6b880bb0ffe209c1b88e6504ca0b9c70082cb02990846003800b014e0bfc054806307aa0f0c0e08211008a010c04482b70dd61eb461887d51a9e3494167810f0ff329bc0ef8a848fab070408c87d5053618163028a6c8fab04640e08df31aca363416781c915091eb606580a7000e0f0c1ea800b0422011415b86eb05fe02a4044806307960ba4132826108c610cc08c87ad08a20a6c2358dee8f5b070455781e3150518160ef8a8288c7118c69f42198c0a11ac10c46059cca11d47304211800e029c3778657038a070c3028029000e002c05382ff0152018c1e183cb04221bac3d6826104ba10d43ea8451053637bc6f28df708d610ac51747d599c227ba3d6c3d503820f2c1748c311ace268c9f280b5141908460e281c30c0a00a4003800b014e0bfc054806307aa0f0c1e582b704ba08443d686eb05d239b461888fc84231bac1ea83cb05d2084475347ad87aa0f2c37582e91862359c2358a088caf001c00580a705fe34fc377884f1a911816003800b014e0bfc03183d5078607041e5820704120adc37586ef05d230c46b393e5140e26845058451016a118e2358d4885ff192c0238820815302a4005806307aa0f0c17f8045056e118c427845088c707045bf81df15ed0bfe047800a8153029c00386eb015108662348e94815308641ea83cb05da02a210cc0a713d2002a054c0a91d4e029c00582119862137c6bd40a988c6029e003821905fe029c3748e7e814f002c053820901520bfc72e81c3038a18141088045005211ac4e9421185fe350c03180a70432181429e8d77020e19c412a82c3001600041b8882324f20842302c00b014e082405482ff1cba18c46a1806304ba00042ad921911c61806235891885ff002c05382090152018c17f860104ca09743028e651bde129401c829b0c7e498c23391ed0899181623886050cb63f8a302cde70cb64b941b846018c0211c405382190d9a002c10480a9046e181426c87f88c0b07140e180a7041218140148063043214f417f811d0b66168400580a90996129409989588c0b018c30080a70016082405482190a7a0bfc1ea83c3008a0adc3028fd9111e1f7c1b8885e8c0b01142288bd88c03001c05382190dd214f4240c4d91af50bfe0538219090214f417f44818016029c10480a91a7e09946a483e588fa032a10cc00b014e08240548063038607041f2848104c2097430282191a6235246a78d3f1a7600fc319847d26fa238c8f99219089e085c92c8513062e34a402181728433018c00580a7041202a41f2848104ba181430085b300c6002c05385a1041202a426583e509020f0c1ea825d056e0864302cd431cba3a1473f80010286195c31892b289030f942408e7f0016029c10480a9109e3972240c00b014e0824054800703860714240864d008a08cc3d68029111a0d8c4808605094a1f52480c5b30b42132c0e089af03c628c2240c0630016029c240820901520f541e182b70b66168426582198faa08643024481851e251c4808480928f011450949018faa180614d84d71be50f9600580a7041202a4031826507ca0a3c05c84510a4a12066a1829b000111462288d3e87cb07141ea83cb014e19b4005826504aa0bb42d48209000e223407b85a10152018c35183c3038216bc21c85fb09021804480876f074a15043d4923b07ca4b6c0f18b93173a2e7c5718ba31167055445943e5986a2e5c5888c4b1892313c1f281511165240632081c119c224043a58947147e07944d44947838218a43598d449203070c1e583d1031e0e12300c5a10b5e1db49bc85490b2112061e183cb0872002c03183d5038216a42d787570ac215ac3b99359056e35720a6c14d27c9112e6bd82cb1c150536556808917a502a60e181c5087e011c01440a7814e02a417f83cb07aa02a417385b30902) (ReplayFast.packedGroup 6 0x40e00386e9079616cc37780b707aa168401b80a900d201b417381450206132c6b3928315762af40e584e51d09051600d800d003a0f442d792fb215a109c65640b7800e0f442d780b707de032c1928145041219b4377822f087e42b49b18cad0a6e109e3b3870a828b001c05b86e9000e0fbc0658145064b31644148a00828b001c1f780cb09860f541e582e9016e01dc0a2822f11d64a5c005803700aa072c098806f084e20cc9768325005a00bc694442788e6109a192c47308c2371a0e5c0fb09be072a0a2c00707de032c261884710520514449846d0649224e0808535006d0c9647e82e500de0c92261c46d08e639b44148e84864b380473683251b8505160188033038207144148d931bce130c0a24879803a4a4a226c44d23da498a423c00707de032c236847311bd0fbe00380b707de032a2a9c1e515d10fbe006800b009a1bbc117c46d08e639720c1c18314e2054c543418382ae055453440b7819611e406580b7000e23ac2368e64828b0ad407040b7800e002c01b800d00aa211c0388145120202dc6998e13005a135c03f8e0525da23a44148892816f002c4238071028a001c48083ef00de015401b865d016e00b469b8d2d1232353c117928b0c5e34ec3b28d52816f19740058055001a00dc003807f0fce4bb407e88e92186060c16680b71052430471041838016015432e803700fe1f9c07e934b24ce1fa41ea83cb00e20ba403780e5001a01dc0038dd519c611942a9818301f604dc271882910f239b21f7c00b00aa00dc7168d491c163a9c0168de0828b001c34b800b108e01bc0388055001a00dc37588cb028a0fbc16180f311ea002c02a884700e201bc30989471a9234cc48c865b21861c0c07e8d5311c222fa4a3c00b108e01c402a803700ee16cc0e085a1005a01fc3f387eb01fa49e44a3894b09962b5454680b505fa38b48618dfa9297002c4238071001a00dc03b80071546148c13b86c3076208d24a3c03704e62a8a0a2c00b108e01c400d801d006e01dc00381c1195a18a432686bd120209cc0a28b8717b202d460848cb8cde001c48c802d128e232c7058dcf11923aba4a3c479271924666a48d2d1a66355423c88c887df211c00386eb00ee0fba423c847000e24640168d2509be13646a786eb1a852466005847900aa00dc9c6490b8c621132423cd7b108e001a480c00b001a23d623c88cb919611cc73f48cb88f211b44148e6491731bac00348939c16384c9be8e00910b12fc291485f9c0a0b2c6bb484789be136475386eb1cfd209e1d281908f2b012c3ca4105820a3392108c2111a0904be024812e90431dc43d447ff8212045469247d5912639fa3cac64d056a08c229ac4c325411356092800a869f11d4065415ba54a056a0cdc00d0082002a0add25d14d1040e00580a580d2029203dc4690195001e1a78e83000e003426a8e69019601ec6bf806900de34446e9847908ee3a9474c935d0c8a4a5c98a8d4d26be369c75c8535005a144c09d819b1be218f4193815a80f71e5470780cb09aa39a40038055001a0d3c74181db1ba601ac688847908ee3a9474c935d252e4c546a6802d020614d43b9807a8a6b4a5c322935d07860f443ea85348ff31dcc1a447d587aa0f0c1e88269057a0d24489479581961354734800700aa00341a78e8307860f44038806d00e635fc6888dd308f211dc7528e9926ba191494b93151a9a11646d38eb9005a040c0cd87950ee6393c1a484f906462a723cac25f273237c226ac0cb09aa11b468844d5800e01a40358d7f03b6374a003c4d5000d195e32788b889ab195c752834f1d060f540e183c3038207143ca812b1a22032c2428e692446013426084d48f5b121406547958cae3a94065834f1d0611e42358d111cd2010426092a08caf001c1a78e830cae34449ae8c391cd101ee6f88da71c9e06cc03d87e90fce486407e9361010a3ae43b18ebc8caf195c003812b0082023232bc3d5078607040e2826b00160ae4095804101b10d3e1a784d91afd135615c80e0869f0d3c26a8d4d09c60f541e182b90cae049434a8d108caf16cc0e085a1038a037c06c804d09910d3e065834f0cad14d63b9834904650d3e3ca84d51a9a012c1e183d108e2119c2378ea51cd23a6413586470a6a487494b93150466034c1a783488f2b070c0e2922308ce39a234ac4730195135606584d50caf11cc68846058586065a26ac4d91afe028c0348006894f003407f44639816078c5c7445183be2a4a213ce251d0a4c0470243ef826e03ea192c1a112150b2617f846b1ae10a7e0778be6842313640e5c5b30b5216842d78d7709ae36020a6c57902fe372a0a2c8851a9102ee4cf82fc81530514348800b001a02ec6738071028a0f0c1ea80a9057a34446728cf500de33bc29a8cf3042a207c07e88c71bd233f41b287691a3902a60a2800b0176339c0388cf50cce339467c803700aa00340a6829b015233cc1348cfd0dd233d467c8d15059a4d3c2158d20829b051400580bb19ce01c467a8cf9006e01540a486e91a29052616693852601051600580bb19ce01c467a8667040601bc6778cdf19ca33e401b801b003a34340a282c9059a0b1468a814d1a0a11c44648fe31a3a340433782110d461a5c32588cb0c52346437e862f25aa238c47088e524324cf407e8371118e37a46798cfd06be13540a4869519d6)) (q (ReplayFast.packedGroup 6 0x1df2343c6870c512ab6020808a866b0cd41ec422787f2089c0b28344953b01ac0c94a8d80da2232543c27904e201b495a4a7180da48fa537c51d2271284e06a82b6912315cc8e8473982ee0e2a33cc7390e7a236c33c4229861208a4448878d142529b658483931805291e39493d8942f039411b82ea94270c24448841d0f1e23f2358c6b126b5283636083d094171b0c15d4a0784820e0a0afc6910df105660af800302b1281634886f2841b08344894a0385061084370835312d619cc8f04a018b324d9a4fec78f050e0f62114c3f904521cb41a349fb80d202323adc0d70eb527c6348821b04e10c2e0e1830b239927ae873909506b244fa4f4c27100da09e212ac07304a9279e0b08165005126fe01180f6936f0fe41e78335056d266e1e783c107aa266a4d7c18516e5268e5a1817f19490c36186870a93430d1c1a4804f04612676186871f24890d5e3a7835692270c2c014483d8e5a1dda154c2f304fa0fac2e186a701620aa441e887b12251d6e2ec81d88eb31d6c3ac496b85d225ac176499ba3b647f41ec496b80e2223215fc2bf069925361ec91db12970a1c314494784520aea22ec04d08b91c26384862886670ccc1ec49198dca18a23acc7590c51130e2ea84c2922713a49d042a98d4e0aa2487c6e10de5240612482708c130fec30448fd8c5223d41278382857f0f3c15f48f58e961d5431442a981620aa246fc22304e1233e1fd81d491971b6c36f8628917300ec9cc429f88d60a7a459c65d2615224e9ed8b5c8fef11dc3fb487388ee30ea1dcc3e30771217e32d92d481ff079c07f40b78c7a02da423c3e71165200607993c089a7139c439448d891a134a3c3c03f263d017e02f93228e031e1c38047d5833a4b8a3cec40f1fd10f461fe83d08e83019c46746c98b821e7225ec483263900f601e84bc8d3f0fac9d7463f87fe1a7a304c5d522950cde03292f08563193415841cb866e072a0cdc64f0335179e029922a8b670fdc8e040b984d602e22d7c053122514d621086e5048a478226ac1d716be0372261c1d503ae0264901448182ce076223dc4150f65118612092c888b71d2c3aa8cac889b177c20f87bc8897172c27a85f4884f091436f91e0863b1a4418e43ef8ade474218cc41d06310f4639487a687970fe48ca8346876f0144299936286db17640eb436b8d9205d21a9c4210dc21eea192c74d26890c7606783ff04360ec48eb8279079e021c044834502c24a62172c21b04f10b261a982d68563012c15a8234821b1924086429f806618c4487865b0c624b4401988e311c247cc933844f0ae6046a117c36d076e0daa10cc0310c66243a0e5c13f0e0d071602d90c2833701448e7414d80da20020a2c4f9218d044e035922881ff077c0f58a92816f0c9c10b40a9863a08ea01bc359047900d603780fe800f00dc05b80351a0a001c26c8ce6806b02dc01b800719ce22e426f8d14800f02dc01b80a9000e044c0068035024e14d201ac0b7006e044c01a8d0900de33bc2a885a90b5e158c2d08d0508de17d469085e71995044e05b803701524a6c01a80b7006e342405485a90b42049c68285f70bd2044c680847b0195044e0e181c1038a10fc0268029136a077c4c64037806e044c03484d4822700dc01a800707aa07041e580cb022601b404382e7028a111410c86e90396359c57c81df170105160038035028a35e473082ff09b239ea0a2c3cb07aa001c01a80370196044c03682e7010e01ac0a282ff1c4235c47008dc30596069457c41458b5216bc01a856307960f54173846f05ca371c2a88be88227066c005822f11d6044c730846f1cb9044e23484671cf500de01a800707aa16a41e585af0226002c01b806d00d201ac1738563028a05341588e2d1b7a38a414f855115ad0ac601a8113001600dc1e5806d07aa01a4173814d028a16a42d7806b0ac6001c225829f25fe36e41658d60853f086417f847105c905362d485af00d6158c55d8abf029a29ba0a2c113001616a42d7803500d6158c00386e90396002c03483cb00da0f5417380371ace2aec22f8abe8227001c0cd81448207043c1584035816e001c0818035015223ac50b80ca806b040c00382c9006a002c47580cb08e211ac72e403582060b2403480351aee029623880ca806b040c16480a5079601b41ea806905ce01ac02a819b000e07040e28035053e0fbc0438037022623ac06c80db07a23974147849f000218c41924035800e11ac2388e5d1c0a371c325926b11d6080c86285391a8620b401a8d9c87df0a7c04380ef15750b260cd8103000e0bfc117800b07de01a416480ca87df01ac065846b03b6370a081c103016e001c686819b07de08bc005806900d635ec0ed8dce87df040c05b8d0d000e39fc1f7800b11d61f5406543ef80d212021e8c1c1038a0ad406c4325807e1132172c85f1c4908be0958534842300fc31f9262839738cc034860882071a1400386e90dde02dc081800b0422072c0a2804108b50846172874105ca0f541e582e90016070c1e181c508b6359c0208439042209b46708a03140a00a2108c1c3038a27044e180288397116c00583d50796049413282ed04a9040e00386e90dde02dc0068103028a072c03680710421072e0e580a519f1072e1ea83cb05d2116c0348d6707860f2c04384390ee633845f241458382071406c86c301b5) (q (ReplayFast.packedGroup 6 0x44e431d8767228a29bc25184491112222c47889050b0a1ab43058719062e1e1c857826b19e91e1e3b087690ece451453791391d7a1e1c2c2c28f053a02e485744a99d7a1da43b09151227218ec34886ef0dda45348a784a91f4a04ac76244a9895200e42c293469d8b010475fc9fb09be3fd275ec76922721d9c23491449d7311a489c4eb588d244ba757c46922b53aae234917294df29bc8a84ea788d2438a752c4691e5d3a662348f169d2b11b48594e8d87ea36f2744c5c9072e150228ec51d23513a16000918b064244fa665c01919952afe1f98abe8a3b465c28e91729c530fc471484369d07458c8b3879322bd39fe7aa8f5d0f263d6273dc5c90a82168c2fc4e7388d242e2736c3f70f4d39a62e48589237534561818d149ccb1afc6824e6187ee4ed271bc4210f751ad635a935a97931b243898bc893eb01c44fa4de5882a07726d0c4791c6d27c61d889f08fef00c43fb4b8d88023682481c40d1bc9143e20991aa816f00ec05b43138626143a1eac3d5000e1a8c1e182bc8fa7019c48147cb80de1f2a2aac4150aa91a3e0bb92768d131a24347434d80ce1f4a106c3fb13ce08341a6457795c215dc5c64e5d83ca07ac4b34e598eae1582727c1e503d62b826fdc34726720d125e9cbd31fde40141668ff297a72f4c6fd90d69bef07c46fb4e47877a0e12721c017001a038252bc5750af6295a71fc42307b11176263845c9c7711ac7974e3788da4422719c46d22650afe15f84569c633cf42358f529c5b3cac2358f249c530f1c1de834681bb007c00880dc82db05040b640ff8bca03fa52ec47908da45722dcc5bd0b7229725d3d32909990bde17b8b9705ea2e4217bc2f705e62e9a712c29d05363ec2710c52308aa20ac327834a9c3b190c323834695672acc5654e0b9c16115a2bec57d169a15dc65e457d8afa15bc5a742bf80a60afa07fc5ff01fe07945344e1383d629fa707c1ef03d629aa705c3fb02ca01340e8426f840e09ba702c459002618a2066c0cd0051380630b86250d95128630784a0929b0fe44a64be583e22f92137c20904dd37ce8bd84791e952f960f28b848aa707c40f58552957b192c22a445d8c96117219cc04513f50cce19c8332857f0fe40268051057d12d60f781f109692ace55e82f115652a6e54d8be4997716f42dd8cba9227476c48983d897cb2f946f98bd697a70b3c16590ea95372f4c54d4dfb85aa447a1b6c0d106d937de0f589769beb3e6c15290aa85c300b408b82e09be70bcc5504a738bca4aa40f581f114e537be0da8f29036640a254dcdef15352f4e17b82f517a506d687e8f23036a40926f8c017241537be1788a989bcf175431f4de5830a0772395c71d0e5534162e98d049bc717545c34de1857a013c95f4dd583be2c622c9c5d30b261ea26e9d1dd0f3d373e1818d589b97190432487769b8f0fd49ba4dc3849209da4d1c9af134536f62ea81d69b7301a4140409f8756090404f83189b6b01bc0c74dad8c9a08d26d4c3f51a7d26be0be89ae919b007c18788cc9b4f300c5fc838f1815284e10e8a129b47003c00680f68e13475438485b49b431b1c6cec7250f4d34660758d189b27174c2a04d8f8c921cd2203c3e1071e1b248e5840699f3061467c475b87fe1d6a240c5d507fe03542404c47881e311a694c1511a5136361fb91bc9b030f741964d7f87c21e7a6bdd1a70f4135e639b87749aef0bfc1394d678e92359a6b8c7490ea64dfa6b5cc891559359e3a98cac9acb157c3af42c5858a0d9a6b0c58b0e69357620684151951356613e83e30fe5346636a8d188f430f9c3d0455d8c3615726aac81310aa0cb26a9c00f003e05c241cc5e30b690c6e9df8b5f02e10a9e41c87f306360a9a1b5c40106d5353e10f82ba8d0f1a343434d4d8d2209da1b4c39106d135261f98d3e9a87102c75f4d3f88364a9a69dc31107050cae181832a8a1f143c3854d33881e311c39f8181255d34c639a87769a5b1c4c2e0815525f10cbe386832e9a5305545e84d25840e08241384d218eae1df268ec5d32179346624884e909c134560c08cf89a230fcc21c4d0d8d7e1e92362c5d70d8933f61388cfd04ed1b1636282af8e4a1e920bac5d702ea1ea435a86c5055d341639387a49a030c641e7846099fb01149e84cf9881e1cfc957879c99df0adc3268cee99eb191c1194cf386221c744734cef808a08ca675c0532605339600c816a8e571cac3144ce3857a0ae4025935499c3008400980da92330ff458046e38dc6246266fc633042d332e006816c994b0bb417480712535322600b800d01b929b65368c0a98bf346c3c98d1298bb13647fa44db89b61ed2063c289018e3f92629c7c518c508ae0b2822b06952bde3428af698a301cc1754c49848a0baa623c73f0f6d1c7e184872d0e3e23f261dc78f266130d617682e70ce22232618c5d124412c5658a93d8982314342da45598e7e1e742b98501030215620b4c72f0baa05a25f4cbe727520d1253ac41f14e92f9e1a2865106912f7632e867a82d305a45c34bd990320eea5d1c3470c9a26825c4c27104f201b49034b878b1646ea5c0c41301d64b4a5bfc6910df50b2640988170fe6210c1644b5d8c92190c37849e98dba1eea358c6d90d61031606289e900512c5619f93be95ef19cc3bb4ad780d201b41734abfa30a10d2186c50b0e921c7c1864abb8ce6) (ReplayFast.packedGroup 6 0x199c297458388d63e347d7842f0a97043c995451d8c5a0a7432d846b08ea14747c6853da18a0b2c081c103105d147628e8f8f0a5f4bd4862452188d611d47b58f6d0a3b011c2c7845685eb13ec27a80df00ee02a437580eb019611ac17a44f3853a3e1a263c06d008a097404642f580da4a7c7d5862d05ea00ac02280471f063ebc7b5829d093310bc24ac10f24c60c1e4cf830085eb01b404540a989f613d40548ed681d70b8c07d40a9819634dc69c846b08ea3e5c7cd80470be217cc0458457002e14bc41a85b480ef13ec27a80df0dda1bac03b82f51f3a3e2c7cf84790d9a197402d88b311c203f49a588e925da499c471862d0152080c7d084e3094603ac2b4807f1f0200cc2918f9681d7102c477862d01d6126413e82db101e210c2ca8491092a1aa499e8793060e1cec3804499973207cc58942f589ea13ec37586ed01be032c23c84c680ef13d427d86eb0dda037c5ed8fc31f7a3e7424c84c700ee096c7d1842b023e2ac456a8ac90d4e16cc56d40779f3a01dc13c8f89053a2ac40858f6f10de0b8c1d38c2f05ea3112263cfbd1f8611b423b8fa91f6a195c29185f31f7e3e243d28793053a047c55a44998a7a3dbc0858a9915460a742368f890a463ea21e5c3af25290e7e1fa81d081531974054412f808604ba08ec3fd0b9a43d203ec41b0f7901c6035937880071a443b3807d000601c40288047040a1d843b48053069601341cf86ef057604741e58f691eca3cb4190829d17a90f2e23b805d2336448c82d8fbb022e22e21cfc39f08ee11cc8bf439f9eba11bc7a84205840a3d740db8f06840b06fc0d9905a823b3c7c23b90ce80e31d9c0a2800300e20104377804505761d843b4804306961d9c2a3807d023a0694102831f0642418a102cbf517aa0a7428e41a5a24611a488840718ece061a001c7670cd61d843458003030e10fc9af84590a26127c038846f08ee3da47a8935d10521bb47728f651e5a3d9c15086350d261ab447988f7120a1f7c2ad8f1f040e33d4118831707f21c6415e86fd129501c60c38f5d1d463a84239805d22fe4d7441486ed09f23eec8cb912323320a8408b8a990292137c15d90ef201201c49884187830e3d742369166830f11a423b8f48800701f43b487610ece000c0a286ef0dda0694234911122ea024c21481bd08d2444473b8e7922ee3aac0c38cf50e620c5c753839f00ce494c98041a5a24646642149123232e466c0d2811d030e0a741908abf1c522f520d2cea11d4602e4398828f21de019c166930124e60bea0c3c11d053a0c845eb83cb17dd05160a2916708ce45fa0a2c46f1d5d047673990ce820f034426640038d16116403e876900064d7408e846f028a041c0004145a6ba131c8c3809101a64464049829d028904763458459098e01f43b487610ece466c8cb8635020e433c190811d053a448a08ec11d01a6448c049814588522f5a08ed0c7250a43bc03590990426220446341078172034c04840038ece19ac345845900063eec083811d087e448c0c390ef00ce051437486c3233202e40a4829b219d05163b3917f0d1611649af85d1087e133c2d28499089605120c3c20900da2a34916874b08b6232c37b41458d1619ac275845f184a276c3a48628823b0bfc0a286ed2246465c87791990542019c0a44107820227ec80481072245000e237838900060404048400380fa1da4335811d212a06ac2a8800306a22a344f540038ec21da434581a5212a462c03e80651d223a4c1cd886710ca486407e8805118e061c87380030e624d8400041a5862e08cc742411d8d16116403e81450dda13e44fd81a5023a428426f8fd6823b154408e41a5a1ee137c7f8411d86b22a9c3ab8a9e80fb1a2c3b48767228a047403e8691034a116423b8f3908de44fc37684f91d7e453a0d2d145008e11dc79c407d823a1da43b091510ece1a2c03e8f39008e48749af81a5210201ac908826b04ca42bc88190db0c7a022c102813d09e63e942ad881f01fa499c6f484a306a2153454e44f3a6ba049462e913e840b17448a8903d0a962e1c05b85090326207c1a880fd1bd106963b4811d00fa3ce43458767228a1d848a88521243a011c0d2808f00d23fd404884f909b244fa0d2c26521b6199c0d28894835301a4045407d8ece1da48a28205210206a402c84f31f4a00b42c1807d022e440a2c1c7670ed2451410290810aa206a408e876122a21a2c3f6920d0a42160a279c5850ed204743b39145040a42040d4876122a21a2c290936d09e516163b4811d26ba048489f4205823a1da43b091510ece451434582050a43144c2909269207908163b4805d023a1d9c8a2820511861fc40dd84bd1f4a4d7489f8121010508163b482050b0a436a102c6910409161608e87690ece45142c287e701fa499c251854d0cce1da4881805f1bd21d047fa83510c09161602e85848b0f00b49cb45858376161c2f4913f26ba3e9425ec02d022a01f208ec769023a3ce4881811f097913ce0d485510b0512f63b491390ece45143b09151023a3ce425e888f0fe200cc75e922e8953016c03f411d8ed2440c3b48767228a12a489f85e90239128e3339290823b1d843b48767228a29bc8a891390c763af4254913f09463e942528449111222ac08e84f289471da4254913f0082128c8a686e909ae453a251c769095244fc75e876122a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd446c28e8f1aae048c03f8083005e36c419d82b1001222cc4709267094615340c08ddb00de48a22c2c05b2602084c47492ed0b0e16141ce83d7078a1bac9c582bd076216ba2c2c653029e3542109c68100c70e741348e0d0072343c1eb83c5076216146e880630426399c02985af08e63a040a4d38b10520af2031c3b104d200e46878e2f023e052473380331192018c758876b1d2d052602d8e2f093216bc14788c91d6219bc0a48ea88b0b0e741d583b104d200e468785850c09195e08f84a88c7b04f499646059a1e399c0198e0d1c5e0a0433386050c7a35f402f810b10664bb4254463d8cce00cc02d878b00de047c25487e90fce47cc07e92670476128c161854d261248a47588da5182600f474b87711d591816706805b1c5e0f5c1e682e91d524c0426f88331afa4bb4037858700fe4d0c6a545858b5e3834147805300b638bc1eb83c50b0a352c15e811710523acc74084730b0e1fac93c842f0601161632982b5029e1bea290c63117b912d6016802f1a550e7601c8d4c873312148d2434d8c62403a19cce9708f2342a191c3650aae18f2101ce7908da348a0cecd1f08da39d209dc13b1a1611b4731413b88d211dc681403984ba099c0658039073204ec0ce83d3079a0e043c685a70f1616b432d85630a421d7c337820308ea11c470483390b0a0e72101c4751c9506761a6849926520d3429c92fb08e2080c1e283d3069219bc32d83cd086a19ec47080fd033a387c6ff8e530c0a4c020cec39d1bfa36ec6c88e171c360674191842b16590e7603388c71b7e4c046eb434d8cb611ac6e28e031c8a3f7407e88e10ec603ac33d413b873200e4065826704ba0e7409d846b096904ee2d385ad0ad601141e283d30ca64ca422c92fb0a2614e41a482350eb604ec72b8e191bb636c43ea8ecc82770f141e983490cb60f341c086571bfe37046cb8e5506ca155c09d834d18fa05445da46578cb6195c6dd8d911c2e0d742ab832318f9195e1ad86571bb2362c31783230dfe24246f446579fba20c4462855706b61e243318ca718fa1d143878dae873b196c1ce85208c7b0b3463544b59b8a380c7228e231fba0d640d1937a887712d421d8ad103c62a4a31ac553122e17a60f481df177d0e6612e8267019600e41cc85e90932169c2d686350ea6158231ac045073217a4994925f0a7218d22f4c06b079a0f4c290855f0706481423583c5079a10cc1e983831cea380c7228e231b360d6c2f44399879a0f4c1cc8383032118ee238846b1cbd18d602283d7078a0f4c329845925f60d2462b8234873b11d42388e091c963a7c19c80670b0a02121ccc3990a4212641ce84751c55148623584751cc50e76307866f07ae0f3417483c508d611d42388e091c9639f474e8e63059a0bfc0a7833908660af46a38429054230b21ccc65b0f1a1e2c2358471073212643af8e0306a21d8c6f4820325e90e663aa866f0c1e011492f810107ae0f141e981130ec60d2411a828f04060e647118e2705fe053c15e43998cb619ec4729279060210a46ff8e530c0a0522101c62d0c5e03ac74582ff1d75025617e884924f203f447287410cf618bc70b40398196099c12e826b07ae0f141e683d31c9a3834717863500720d441ad8eb1012a183c33782e91d520b3410181131b4a0e643b184351d663ab41a4842b064631921ccc3d7078a167c2d68e9708d211bc7338e8126520bfc0a78545057a1cbc2d742039c5e157c74b84d709be11a47408d7d1cce04a40a78520812b1e343c584990ebe399c2af84691d2d00e67068de9105a01ac03382031c9a01141e683d307320e0c3aa87570932399c2338e8124be04a40958d7d1a96063c04a803921490e667068de9106248947178429073a0e640de81af062e3a5c6d28113027a162c0b8463584d6097470682671c9a37444638359106248947178e4d0852068c1ce460b885231ba302c0671bfd17a621481af167114866a58e4d078a0f34219811908522ae228ec1bd0739131e33786e689331e3c3c68207087e194c3144495a61622fc75d43399d360bfc73e42819cce084e2368d0e81d718c43178e708153199c02f8881042101de1fb87a8805713d427d86eb0dda037c03b80a91f863b740758f6f0502037c7de8f9d1f120a7431c8fc304263e8c215802b05ea3ea422c84570c9e17247df87a50f260c846278e2918790bd617a8210805700ac24a42f5904649e4087830084273e747e1821300561262109c2131f2201b4130808c84273e74333805f105a4864109926304220c5c01d8fa91ef6339494f42819ede01847ce84fb098e3e4433382cb085e043c9a740eb8dda02a427d84f501be01dc76e86eb01d613ec034929f1f523ef40658f9d00d21f6c7bd8f910cce0a0414e82f51f110a0603487db1ef63e44033866705020bd6022833904ce497c7d18f7d08be198a140cf9100d23e24045800f24920842054c07709f613d406f86ed0dd602a41408ee51dbe032c23584751db23b6c29185f30cae3b5477087a5053a10bc3c98be1189e0ecc13c428189f613d437582f50a3a037c0658069253e1484140846b1f19161631692f48503197431692f50501160e14e9262850301a43a082c305011486235929f1f55147617a84fb09ea037c03b80a90dd6032c2908583008e116428e862b0b0a3e4a28ec5830a4618b428e8f7f0b0b) (ReplayFast.packedGroup 6 0x18a433484df1c2900e61e683d705ce1e3c3c685a707a616b410381db1afa35b432386290cd619a41c5856b1b0a0c8c6c14033879a0f4c1c580331bae137c6b14033807235a46b780331b0900e601c8dff1c3238542ab835d059e31aa01cc4df1ca63b24019c5570d1d00be73384671d0100b696b800580b6001412f825b005a19443bf402d807200b402d825f000a096c019820719fe33ec3c7878d078a0f3421a8d23085628bc55d8628800b00cc02d825f007200b4687865b005e340c3189307040e001401c805b04b600b40198cfb19fe1e3c3c683c5079a1e2c01e8629048a10cc214928d1a2e31bc36a8cb4807b33ec67f83c5079a10cc2148a2e800b016c12f8039005a343c0178d030c6200cc32d878d0f16183c3268651044a088c6898d1b092a238c8f9803d19da014c232854d000a33c419b8d1f0ebe090419e86f2800b47cc01e8ced253a084c09e8d1f02e21bfc28987150892113c35280052679014e32d8065242618f4678402f80b600e4016878f0f1a10fc329928d1a2e00bc26b8d06805f016c12d83c507a600ba019c05b04be00e40168d0f04b60f141e9846b08e211d46818d071a1600be0179328805b016c12d825f00720f141e9802d019611dc239828126523a5c740802f8a6e14e41a48148805b11e4340805300b600cc24c867304960924122878f0f1a194c21f928d08f2017447492ed005a38d426b8e27271634e40dc84bc805b11e432d88e124ce046c2a688e925da00b423c88e925da048c0dc8082805b017403f802d005e025c0bb819300c604f49c58d9e812f025c6ab83371a5d025e07c833727163a3a03fc08100fe06cc0d38101022e042c031809701f34e2c6e440979be2064c07c813d1abd018e69592291a5d014e02d80330f1e1e34329843f251a014c12d8e1f1ca6135c724938b105234f41708e50806711e402e805b04b6018c04b8e1f1c8a39540e282210436180401988e311d247cc976890b00fe127c0808117021634f495c8d6e812f018c23c865b0f02025c019829f069a06cc30088e311c247cc93381971216046c2df936a838b19443c687890e6a144c30091e9032d025e0318e71012e06fc0d981a71cc6366c6e2853b2429025e0318e7108f2196c02e81c5012e046a0e2c899112e1fc4474808109ba4c2c0178d411cd6366c1a182b0812f15340318e7100b611e402e81c51b8a084c73a8c131cc609a46a0868111d24bb4040802f1b360d0c04b426988f221ac26e42138f1a1e2c339837f0ebd07162a883371cc61d8c73a406388f2196c02d825b00c6388c45f88e925da4dc40dc8e4480c7016c12d847900ba00cc9ca88e925da0e6403f81b9023e387a02dc03900c6016c67b81c50f5a380a0e2c4990072016c67b839d1bfa018c23c81c51c12084c70384d71c2a19bc70c91ad1825084e02d839d00c637f401c8cf7038a382423c84990caa084c016802f1a6a3644260819b1c2e234447092670236304c91b854d1c324e3c6dd421380b637f401c8cf7023e016c1ce80631bfa00e467b81c51c1211e402e849910e601fc70c92ed0cde23a43eb8e14838b194c0e28e07029e221469a82e11c2107163b88e170c5e11e402e849900a6135c42f81231c2a2384474866f24ce4bb470c833700fe36ec0178d91067614e495d405b80c60e7401c805b0762084c68181c508e2052468341c580b600e41098d0300c6071447080fd073a33ec03393011a2e1d04161833d0cde347c97b8cf107624314674926704d2128c2a687cb02921bec15881368427016c01c839d19f6018c0e288e101fa431467480672602345c3a082c3067a19bc68f92f719e201bc93388e323e618c4235931b0fa6342c09e877119da084c68d433d8f1e1e2c373421388d600f20e2c0630d02016c01c81c51a060e74031865d0cf618b43178d131a3622143b88d07090e342a0e2c52100c5016e031805b01fa238423c8212832f18c4242933280b7018c23c805a829316bc075c05307ae0f140a4405b80c60e74075819700b623ea0cbc033067903ae1ce8063032e123407588e925da161402dc05b073a018c0cb848d11d24bb42c388e124ce4c04862865d26960d440e282c31aea350404c860525ee371403784a3249a1534080922900fe00bc6cd46059cde1e3c3c584c71ce91616019865681d703ac38b448d8cba016c71180330c620cf471c867f0c62238c47491f325da4ccc01e83990a263654027833b02e204f40d08dbe867b18c43c68789067a194439a8513089e47a438b419780c60e740cb8585272a38e443586530f1a1e2419e87350a7e14dc6ca848d1c55161624c865d00b64d2c1a888e111d24bb43028e350cde38f497b8dbf0cc635b426c8f190b0a389a331d2670946153403787cb245204046ca81ad0105181630284d71c4d181647492ed00b618149c581151a71181603f802d0b0b4e2c69c419780b6018c32e839d260216140cb8e870246181419e833b1d8e36ac317802f0cfa4b84254460580b64c048628d830cba4d2c4358587010635441588eb71166238493384a30302375c037805b0562026475b9223116604f44748dab25da00bc03f419780c61a04031839d0cba016c9a590c50b0a126433781c5058621ac30292f70b0e0d444709267094615341d8839d04d21aa40cb86631a4d1aa6697866385621bea302c05b0b0e)) (q (ReplayFast.packedGroup 6 0x40e081842b08de44120b9c43f08ea11bc8aa4103887e11bc75a40eb887e040c07586910171040e05c8691020502a614e80a882070b84081918d066e400c21f915d017200fc8c9817321d20ac409581871f6a0a84333805f105e49e416580a905f643242158267228105ce21f915d017200fc130825d2282446c864842b02e60bd2081c337017200fc00e8015087e196c2358ff70672040c86e82612262441c19e927922ce10ac180810101150cf621f846b0cb60b848af833b8c5a239433d4103887e441c165810300bd0ce6235843f007e02e419b8ff705c2457c19c90b3053a441a19cc62d0cb60974883852f21b90cde00e803f025226fa17cca31088e28d2170c03f087e0ac409486ef0dd60b84235916109be3fda170d18f09be400a158c015003a022c01f4269931207a451c419f9cba067a118c42905360c1c1b84213933e0be20c3d11b08d6441a0b9d0c9053a463209dc29b1f6d03ae075915308d645ea075c47108ce457205cc015003a023c01fc43f0172084c01f825f02e60b8437686ef030e09a409d82b100622774236915f22c218e414e865f0d2603ac931881f104623e493c86d70f8e0bea09dc213087e00fc12f86150c3a0b8413481870dde1bb40b98c59017204ec00e8015046608c498783d107f211b421f90dd22c20b344f089dd13861f241e589ce85c310fc01f869104bd0ac60b9803f087e3a52134c173007e10fc236910682e709a421f803f04be061c05c869113c227743e1857513ca05cc4ec4269887e00fc12f80b904d21a444eb857b13b9097e23b8a5c807f0ac43c882130c2a005421f825f1e7a0b8437786ed0d220f447aa8f291eae08cc31b86931e3600fc14e86ab11ee1f7c2c1425f856209a421f8187042602e430a80150886067419b86ef0d22097c1e882330ede1d8474c8ea50ac216648fa901f080211a47a08f25053a198219bc43f064711a423a8f3e84bf02e41588269033a084c21f84430dde1a441e887a51cda16642b0825f0ed23a946d3857b13ad09a63938268856302e4158832314ca05cc22f8a5e864702e41588a61087e061c109832308d211d479f86ef0dda3d047a187930f623d143b08f46864702e41588a61087e061c10982e10dde1bb473f8f570ec21ec47ad42b185620c8c19b843f030e1f0c4f24337866e106c0b983390aea16044c4433984260b8437786ed1cfe1d843dd4337887e061c3e187c9148a05cc22f8a3886472784158c43f030e0ac42ba85810d220c8c3be833713250ac634882e08427084c15843378d221f243e1833704f2265c30a80151a9234fc1f88234866f29143a78a3886470ecc4c987c912f10b8621f8e3084d310fc2218d92833b295c52f857114b505ce2f0819c817310fc05c847708d2084c0c384751e7e110c27d8f25085e05cc4aa809308be25742ee87690ac105ce27d843f003a043c08c8ee925363b6205cc43f027609a415880b9087e29740138015004611b417085c90b9617342e784fb01b63e9c08a895f128625641d080b502e625243778e8306860aea170c441088616d42ee84fb08da007421f802301ee3fdc0848322817310fc79e813b04d20cdc170801d1e5202e408c929b1db50cde27d82b085c30b84191c45f12b90b8640585dd12b6475422385cb12b10ac621f82b11e7a119c7a542b188e610fc236915284d310fc62c8d0884bf110c72c42258b9624da111c29b0151084e23b843f08d211bc79d41c587e20f2a0cec443014d066e2488910832f0fc421c41598f16177c8ea41498dde0aea08fc05f0c0e1ab208bc4290a95042e0aa8151171503e65fa8b8302a62bea075c2c3059e0b347fb89f521b90206036937880b3016401881a7010102f61fa909e817302e408f810f1dd502e67f981091e51025e6d08e2c810711740cd81d880ff06dc1cd407797ca118a031c5cd00ed01761c1926480b719c437340538a0222b49f0402d985600b2017c7b1155500b66078c0b0f863032002c0cb005a014c291802f00b61a14002405b80b611cc2368e5e80b7341c2338d02800b00b40298523027600bc002864704061dcc3b682070f1a1e3c3148767033a0f141e687890dda1bbc21a805d19f633fc62f842b1485014e017805b093219ac336800519d60c5c994802d0b4e0f341e985ad00a64e4c94b83830ac2018c68f84771d3d018e0318d0b19fe33dc2a781bd06b62d02031c4771c9638240dc88ec80b7016c27a805b09f20f341e28439006501763c5846d1cde388c72287b10856303a02dc0050b62167c26587950991014e1e2859f07a616b439787f90a8900be017802d000a0a0468785e719d6148c994847708e60a3c18b849f0a260ce4740938b0a72352c6d284b5022a07240d680bd02b2200c3fe403d88f211ac68140398bfe03fc2288a7a806729cc9548a7b03d22b42017c02d08e211e42358d030072341a016c02d006600f431d801d0f1e1e34103802f0c8e1a14314403d800a179c291809107ae0f1462b4033805a01a4035800507ae0f14048812b006611ac01e80530bce0bfc15e405383b635d201cc005007100f60028dc5007303ac2f34033805a01a4036806b000a024409583cd07ae0b9c00e878f0f1a0f142d385ad040e00e46e88dbf0172191c15e862905fe19ac3348dc50ad611a401987731b9900e63c7878d040e00e47068d690c8e) (ReplayFast.packedGroup 6 0x10a428e43458cde1e343c5875f0a9a119423a80031d650be63c7878b00ce1d04980808505863b2c2638ed08537010c92f4037800a37e4319878d0f16019c26b8ecb0cde08f401b83511aca377a134c7671da101761e683d30e6e0172112c5050b121502109c3cf07820d1201fc03f1a8a078c5d040cd8016030c06641fd80160324854412fa0263bd40cc8f0a8217002c0978029017e05aa07cc10b01f1067657f81e315c1040e2be8102820b00449734103997e33042b98b50807f07940f88b96802b07940f58ae280170054005803f12aa07a449f403f801600fc0f38978807f002c0fd819c804f100436087aa803b24ac2874015802a117400584dc802b002c109800b020625e4065803f0b1a28e40bf8027003a063c2c786230c2a005421f85cf259a23fc4f780d114620be408286cb21121a9c5214103819600fc2c7800b0c46185401380150426173c96688ff01a204143658225020607a421f8981130a25bc22383068207032c01f858f0016084c082822502061f14318419f8bbe1ee2082c0270c0d008e20c91e08017002c1f9802308ba185400a809308720ecc1d783c90466067c26a80eb819e0ada046c7c32755002e011845d1cba12d4011845d0742002c07591f1011903ae00586230c2a1b2c14d400b804611741ce85b904d2138c082800b124e22dc302400b8016188c30a86cb0de6024c0fe80ea873b175431181050c2a4ec436581c10c7a4754011845d07420fd40058027003a46f404986f3031a1da42f187730acd0a6e011845d0742002c2d880930de607f63b9803e82b30ecc9d14105a3e2008c26a845c81d727cc52493ab1499023604681fd0b0902364b187c312bd00f6152829b2229008e011808d0be60e72011c08d04d217c427d81590046005427a80db003a03ac21b89ad128600f408291d484d3002c134808c886f077c0f0893e807b10fc1e683c5007a1dcc21b45878ee2018a0acc1c102b2475404685f1073b002c134c63b0df105661fa83cd0871002e311861d0c5a117400581030b0e18b422e800b0b9e09a42fd839d0c5a117400585cf038209a48ea8159145d0e760f486370c5a117400581030d9a265c3e28bb3125e247c1ce819d127d0e7631b800b0c5a117427d92cd073a25bc9d5898084d309a4323c45f019509a6316845d0bba09a231bc00b0c5a117404680270b1e181c521822583d2264a0acc62d08ba007400a843f0dda13ec045803c8017084c005862d08ba13d411285cb0c3a188c351800702b21b9c84f83c1083217ec2ee80930d9a00741d983a9186a03944ec89cb16422792005c2130c6e18b422e808d09f617cc2f8800b23aa18f61e683c5087118de10986230c3a18dc94092870dcd18de31b82130c461854365808d0df618ee3b980928c6f084c311861d07ee427c9ba86e68c6307a44cb462f8c5e10b421491188c5f44fc21790fa8c5b13741d086230c3a1b9c05e8e5c8c0f291c18d46058bde032c2b6803e85f30be451746019ee2129480a45e7a22611ac88245b1949a1f0c5274587817a1b9a2c2c9930f86265a29bc5371e91160e07382f31f9d11066e98bb2873b110421f839c8a6f11ac7b0452fa7b214ec9df4281a2b611ac8c1403d807a0a02290c91f0f31145e0bf8fd0873b17641ce44dd83d607c44bc44d583de07ac49f448787fe121a268c4791e750e860f883a08887145c43a437f88420dfa1d0c3a103d625e21d0c3a1083647fc26a803f0126009c00a843f08860ebc3b8876b02d6134226ac41b23fe25f40fb89ac8743179426a84dd074200fa26ec093145d13562f283a1007e28bc1d989d287430e842c844d18a92166403e44c98e26414225ec7690df512d69ec870d275a1b0420193bf017a051c8fd809326ea101420b838d162a1dc401f89f31412293c5128a1d07c609f43c283030911126624887ce892b162c2a0445d88ba28fc04983b313b912360678132890f033c8ec4463888e444222ec1e9131d114636093ac889f1afc9d643cb8bb6100c9d693b50795112620086c10f4d10ce200926087971b0426a4339867238cc79a43a1804e007422187210bc21d3c0c6856a873b0344265439b8d4613421ccc6c1203d0dfe37082ec869b0eb404943498bb203440ec43438806076219ec5d925450ce623c8e3a866f139c9e643078d4e45ca17ad2430bdd084e109897903be26a2109c1e903c6259a0d2c5a90bf106760f689788017007400a92a1001504168f387ff020a339a081c1c10b9e056207bc7350efd0236065803f811a00fc075c01d002a02e6956808e811b040c075808d147e16044bc408d820603ac23a8469017200fc00e8015087e008c27d808d12aa03dc07486911ff105ce14d8306828b0a6c1098142817303ac05c846902e502e6075843f08de00fc05c826d1d6a10fc0a280eb0bfa17ac0de898e820703ac21f810305ea0cdc0ce81a485c310b4170419d807e00749bc801507120234075843f0ede1da427d85470ace067217ac0eb007e0bd41368337866e11a421f8475085e442219bc43f06710bd6075843f034b0bd419b842903490ce6234847522d90cde21f8eb885f7173c2fc42f581d610b421f846905c310bc87c42b18c72160a081c0eb08d210fc0a280eb007e05cc1588103002a007401f80eb087e0e249bc876f0ed2159c2a385fd03390ac60b9843f04da))) (q (q (ReplayFast.packedGroup 6 0xf4c23b82151a46386c1c5826d06ca3002018c0571d66000c01880598ed21dcc768854f1d4500c602b8eb3000601fc0188ecb0cbe016444c825900ca386c03393011c8101962d385ad0fa215ac3b5856280b3128c2328e1b00ca1f446ef40318016015c75980030f1e1e34334803113a21a2c3144031800a37e4131826d1c36348c72084a3006222643f88059095101fe02b8eb3000600146fc8c1504c609b470d8d231c82019c2518031113209643f8930109523b2c02cc1230dda3a4a02bc003000a37e410085a70f1616b431980571d4611d402c8ecb00fe3b442b0854f199e30541d586cf0cf2326a03fc0591d96015c751800308ea196c0028df90c661d9433f8ecf11c6238490c9267016e48dc26f8db31bbe361c09e837900de1f4c0c98e1b0a9a202408d8d2280b3015c75184750cb6000c3c6878b00b2386c338807f06ee20243b2875f1a463b3c2a6811b260a234203fc00b0f1a1e3c02b8ea300b2386c9468671041211d433b8003071a169c3c485ad1da215842a78ccd0eea1cb4386872b0c9e32346648e790a36147c97c830319360eac60a405988ea00146fc863300ce016476889f7260a4c6a02cc067000a37e423a865b0c661c5c11e88e106a2499c1a2405780061dac02b8bdb1a45015e001805700b20176130837525d20e2202cce410196386c035865b000a37e423584711cf23a4c02392fb05fe00dc92f8ec31ab6040409482a51b0e0b2c04a40579da200146fc83d7078a169c1e683d30b5a377c2b5855700ae386c1c588c906ca11ac2388e791d260bfc72082b91d860a746204057800609840368c15011e11ac0238e7880ab18cc33d403782562ab2001ce5b006e348c0018eb300aa00146fc8633006211e410c92d1037e238c751921900fd01560028df900063acc319805900aa396c01b8d231da2196423c821925a2069c0d988e11bbe36cc933813d0c06046a001c05d00061de400580031da200dc6918e5b00ba3a8c0df80051bf200c43c7878d0c860214314866d00ae386a042c0031da200dc6918e5b00ba3a8c0df8059000a37e41048e1b06b623b4511831f090636cc99c8e788007002c72d80051bf21e3c3c683c507a619ac3458761000618a476783470642286a02ec2690016016402a8e5b000a37e401b8d2300621e3c1e985ad0eda3b3c9b0881f01fa199470d82090cda1a2444640598016016410480371cb600146fc878f07ae1e341e283d300ba3acc33686290c8619143208e1d1d9e080c7618e4105720c8414e8c3680ff10dc10b405d800a37e401b8d231cb606e410c405986a2396c0028df9006e348c01883cd07a6386c03f838280ab396c0028df9006e348c018805506a2016402e8e1b00ff37a4416883324324bb49b087f71d9e3a8c3b0843719be3aca02ec055006e348c3c7878d048e094443c805d17b63aca02ece5b000a37e401b83c507a6190c3228e1d1d9e080c1908bf080b30f341e9838300e60e1202ace5b006e348c3c7878d0b4e16b402a80731bbe069c02c8ed10ad60d742ab8c011936092c101847910f2191475940599a4600146fc878f0f1a19cc43c868b04323aca02ac0551da2386c72d878f0f16199c02c88330e824b7c1618ddf00de361c16a84c71d95016670d866700aa3b4472d80051bf200dc69180310f1a1e2c97687f71d461d8c7679361103e03f43a092df1bbe01bc2af8d870ebe0b543378eca80ab386c02a8e5b000a37e401b8d230062021441688332432225c9b08ecf00b201bc6c3807f09be136402e8ecb1d261bb413a40599cb600146fc80371a4600c470d8055010a20b490c93611d9e20cc44b92ed1bbe016403fcd231826080c98a8ea2806f396c1eb85a7079a0f4c2d68e41006e01a4036806b1b0e0b9c70d8ddf07020b2c1ac81131da215ac2ab8c6a806f001472d83c5079a167c1e985ad00fe00dc1ce82f90ece1db41c18385068e0534132838926f22bec0208db30a92076407c439d800a37e4190876d1d9d0be601b807f000a396c1e2859f07a616b43b68ecf068e0be49bc93251b6639e42a4936e85f3002c3b38ed10f1e0f4c2d682650d121f6470d4037801601fc0028df91cb639043c683c50f160f4c759839d0cb610dc1d0876305f231541a38e931cf211c401b80471436386c57b86fb0ebe359c8564437800a37e419087631d9d0e860058eb300fe0e7432d80051bf2396c72083c507a61d8c17c8c55068e3a4c73c8471008e286c37d845b21590e76759807f000a37e472d83c5079a10d41e98ed10eee4bec73c839d070a31540028df9062e0c7c6d980430a764aea1ced2fb1cf200146fc8e4107ae1e341e28789073a36cc021853b07420c5c39a81710c9204f476182b91bbe0a741ae8c3f072a2c3a1d0c00518aa37e21cec0051bf20c7c62a42f9800a37e431992b3000a37e41b892591ab636cc09587da80ff01fc70d8ea30196085600582090f1e1e3423a84691d6639e433686450c5101fe7518e5b00fe377c46388d9105a486410a407f9cb6390475182f91066225c4189225105a486411b83c5079a10d41eb807f073a3b2c17482cd0c1608560028df908de11d42348e931d6639e49ae82ff1ab608547614113800a2f8c6348003150d01fe11b8ea31cb600146fc85a7079a0f4c2d68ed1070615841ad81131b660c7c03f439d80ce199c720834506a2) (ReplayFast.packedGroup 6 0x2e61818d2c8043176c1a1401ba25600944de8025022a106c4f18025022a10644e080b90026009400d89db138e1f0c01040b9804a045420b89c8804b0ecc2c9402180360c8c08a401b822a106c05c8a67022a106c20c89ff082e28ac00d8025031a26540be80210836265401281eb03be298c4dd81230635008650a801b004203d42c189608173045420c80b9142210644b881eb01b2283a0acc6d501de2c8205cc02502b2288400993b1143e0c6c05c41598f0a056408a8417080a00940098209058e07dc4c8898d27620794303896483ef0c0c1c892ad03ed0b1e22d89f883ef09f40fb4209858e28a20fbc3e310da214c196814713be276c9df8e4e82b3056419081f703d626420fbc321022a106c0fb81eb132907de190811503ee10640f5897083ef0c843e185bd022a105c202801b004a07dc3d98bb308fe063410482c783d625d2104c3e704120c0c16390d906ca41ea163c7830412081c16682c7214e41bc43b817d125225b414e879e88ff11fc19041f7864207dc23fc1eb12e507de0f7892f123e1e0c08a841708fe27b44a8808d144e25d48f881f7134d11fe4978115080a0c0c6ac845b83d625b2191c3030f0610146ac892f0a1d0c8600992ad13b50566009870d022a106420b841b080a0ef49d887a927b2175c0ac89f914c628a45078a1f136a29645298785060609f41f1880d1f89056638693d903ca07ac4b2411588720fc4009809307660fd408a40b98172269208ac9db12d207dc4cc40b983ee25ca009c61700260094313820701b20454191873502e202e40ac935f12d2116c19089c688b7045419180b9040e05644ea432182aa116c4e8857f064201e423f894513be13ec2644321840e0c8477d445ba0921c4c4ef40b98026006c05c41bb835e3bba0d8c45b036206ec0de8ef488b7116c79981af1df5116e0dc81ad206d0c8e0128f630b46163c2fe85c90c4a187c30b80130c4e0c8c0b5854309ea116a191c1150b1e17f430b8299029e39ec9b980130036022c06580930ede097e12f83231c61045608a81e90a22173c86a8a2d08be28da288c1152596036430b8013004a189c0b585110afa16142e384fb0b1e1cd49af85b102a207d451685a7146516c630b801326be26ac4d881550b4f1c4c824846720a1161652081f5137115f64a981f51281144650c81f513490456965893d12ee03644c88585259a04542ef89950f8a4dcc4b6899112e6185c00980250c4e1cd40b88983067a1c4c4bf8e010d4e46a208ac5cf21aa070400980250c4e3d8c2fc85fb02e2144408a83c503a90e5e39f836881b30e5c2c680cb01b2117c4c340d9872e163c2c6857d01b2032c30b801326be00940b885a7063616e42d845a78196185c009935f0c4e009428881710b9a1e2418d85a70b73054c0aa89a4822b189401081148b4f006c31280130042169c6cc8ef7011e045400d8025207e11c40c79043202a09b40d190328b4f006c0098025088e119c23585a709ee1654827818f011e09b480b81a32069169e22f8a50822b17c441b40d9872e163c012831b01b225ec4ab81f3135503661cb80250b1e0c6c06c80130036022c2be861726be05c410385a712e624f44b28157064211b408a8f768b4f081c2d38155064216c623c846d208606e43b9903286433bdc778846b1dfa1dcc3b68ef506423c0a2d3c94f03e626922cac59508da11cc81f45959dee119c77c457d872e163c2c68a4b08be29521cbc39707be009418d4397872e171c0ef81e112790e5e012801302d60e5c2be85cd003625944d881550b4e43544d9818f02fe40621cbc5cd0e4e15142ca83968b4f15fc4d545958b2a185c009872708b2151a2cacd050e4e12fc2a340d98026008406c836b19c115f601289730b2a0c6c2be45958b9a004c012872707be05ac23245938d2234922c2c1e312c915f60ef89a486d30c0c1b445738d5e15cc3df85990b4a47d41e086a08ae70ef41e491f50b3a1a822a7c3452471152637087c08a5f02c40578ba481b7005c00680da8a4f0c249c3451f8f061704438451d895a1654293451b85161ad226ec74d0dca38da26bc4470b7e14b226ac2a70f41130e2ef807c844b17342ee85f51a0a1c9c7348065044912d62e790d48133173c98c400b8132012400544a98c320e94184861b0c1e09d2226c7510899128e2ee89148907172c27b85fa88cb3d8c2c7892c88bb1a6404e849c8017002c6f6445b80163812106c00b041910fe005894c886f002c48943a18016164a1cec00b13cd0e2e005872a8703002c6b84175801605d21bbc00b0e3d0d6e00586e2818b002c06243598016266a114c00b04510d160058758864b002c261431f80160c9218ec00b08b50436005810c85f3002c18e42b980164dfa13ac00b11f909be00588ca84d3002c47a425980162d82128c00b0e65092e0058cac847b002c39142198016480a060c00b0181085e0058682842b002c344420380162372100c00b251906ce00586288053002c01441a78bc21d3c3dc414d874a48ca091c52f0b8d046e29c9230822747245a48ac903e62eda04ac5010b822f22042c36d0c6901fe0238456803b007448e4065897e125a02cc00b04de1a1a02bc06d04ca4de2018c0151baa2e82001c0571d66000c2d385ad00621da43b980590ac23a8c032847708d2348c73c826d242101966ef8ed1079a)) (q (ReplayFast.packedGroup 6 0x34120e1c1f1038607ac65d8b1f16a619dc5aa84bb0e3119de07784110bc21d3c3c18b4b0922069c3669255114a22a4438881b09fe07740bb856a8387070c2a991e501464eb435181eb16962c7c5aa84d309220b7e07792c483871e242f081a70aa6176c8f293bf16be0b7c0e1867685eb0bd4287471996962c7c38bc65f16a905961fd816503a108d6186872d0365012e11a804f0096008235ac0410d691c5636c81b28e2316649864709857a1bd414384c68a8714142a1870901151c3e14280a08a87011c02185428e1301ac93f4651843e09ca0dfc7490ea61d940df46258efa19443bf41bf8c4a1e9a0dacdef036a06fc0db8ef281b7036c55647018df2161437340f7a16203da37fcb0d0f862c2a328c6510c791bf615e864d056d1a6628286988dc709340c5874281c712442dd80e323be12aa36bc6310c7606ca15fc4550c9e0afa22dc5e108b5029e2c585050bc2029a367d3290575070e0e18c108307060c5488a7702a22b0a363c3ff03a91ade0c581890051159610d91b28a6f166c2b244d18c7a15aa19fc775067e1df219ac005066912ce259846b09a111e623c85368d530a0c35446b580860082356c50b0e151aae00781710041035606a821d05751aa61ff8a128d4b1b048ec469987fe166c286860b03aa03540b844ef89de4942349ce130f861a3e0f58a7c8d1b024c1d98e0e8cbf1044077865e81730e4405c468987924ab4671461d81ce176c2788e6107321872202c40510710c9619283528d0f00640068170827f007c09f92bc89e319840f681e7169d12be27884ae8ae7236c47042af8dc215cc9e2859906a61d343a3868104960aba341cb8d06391a0618e8e368c3b0f7c30e467f861e00a233bc403148e34740b84665874a4c5a312c6c70d6e06ca29ac5350dc21084348890f0f761d1c13a4511883a4ee2274c6730ebd0dce3618b7e81cf039c33b8b7481cf19840f680e686bb1a443bb42a98f1a48d2073c0e70cee2d3c33080bd0551039e33b8b4f0c4a198459180e70553078457740e78f060fd414c90610a22028c0a3841101ce2ddc36a82a916ca46bc58b83eb04fa0bcc19983731702211440c91bd1bca0d845a042a98daa039c20885c31a32199427484910552229445487e1162e215444e881b126619fc2588de50f6e44ac5a087970f260d748e98b328cff0fcc8de467d82a2054c64846798b821c4c3d040d78d86035c500467783ce1982336c2ab10563f9a335c39517ed199668c88a70a1d1896330862503ce2dca312c1ef0cc1144683082990b9e07043c585df087a130c9bb80990a22189459d85b48cc3198456781e914f1198e22393d48cc3024c1d98aa68cbf1b5427387e285a7105c1d382d28cbb2c54049419f8e9a067a162c813102a1fcc43082c48cb710041b58455157a193c3d3465787021ddc3458cf3036519563a88a750b46194c0ca92d90dba1b6412582af0365194e1888dea8c8715f435c86af0c7b1d4c3a481b28c771b642b9445b8eba116a31bc3ff019e0762318c6dd034d18b61c283bf237918a610a8f848c4f051c19e46258be2173c8e3829903821e2c21e85110a6116c62ee85b08c471c6c134461f8b9e13ec068833d1956120a2a2c04d2389125e2e485f50b461c9c6828e89092e151230ed1e501ba181a30dc21f0d1a09e223cc47908da45b230bc41d278d00f6712803c897f12fc55e460b87fe075a2d3c303274d165e2cb85a715d6055c5ac45a782a205545e2459797562cbc0a98c8a8027004c2d345938026165a2bec0130af9132600984c88017004c005454f8026153a254c013095107f600981fc8217004c08540cd80260332106c01304190e860098708873b004c1d0438b80260e721c0c01307150d6e009838082eb004c0ba434380260d0a1a2c01306b5031600980c48453004c114432580260d1218fc01306490c76009831e8573004c18e427580260ae2137c01304e909a6009826e84b3004c134425180260962125c01304a108f6009824a8433004c11e421580260862060c0130181082e00982148407004c10141b3802606ca014c013005100962eb8d0c8037104c8df40138036009430580130b25006e00d89cd03d225a2103c5cd2735006e00d894503ce25a200dc01b0416081c07587fb12d1182e3058df703d2263230ac3fb06d9183648681d08c1737dc51e460587d64eac35387f4889717742c6844a8c0716f491e86c88ba70c0c3f945b9910e16d22d8c4f50bf5169e1c585978baa08645c345858df21a5c37d45838d220df613b804504e10dee1be837b07b10ac6023884c81770ac414e80ba8afb174c3938d050d721abc3d48775077e1a1447381b28a93170c24885968a23027425c88348327004400681928993070c06083d489771f1c3e18b52833b06740ef81e91709128e36e92d8807b00f47cc410789f2041a1a1c3a5068511fe1c88d1488bb1624251445b88421522040c26101010b1e1e482c6880b12ec22e4377800a36da153c3e3054d0b2620582c8818b03540624275883a09d21acc1c311990d0e20e8376857f2af415f4229874a08a2199c41323710c8e3048e0a8643001419942c787ae0d62104c41b05dd07de0698a0a803b00746bf40eb87fe03aa009c3b1002506961818cf8831b0e3c1818d8082471bac17541158e221c3c30640f58b42069206cc5df2789) (q (ReplayFast.packedGroup 6 0x70c87c42a784fa08bc5a18783060635644368813123a1a7c3898b6f014e2dcc0778902845f1a9c3c183b9274a1c844208b25068e247c13e8b35054e1a7a00ecb51081218d40c68b7916ce2c6435383e10b861e7c48e8925102224ac42e88a1003a10a41788b2516120ba45a1822f16f61e745b9832911262cd427286090a524d22117cb430dc20d5c1a98b7313461cdc4818a17045d0ba62e1879f123a24ac408841d04820c7c5bd844108f61b3439b88af05d203941e787391bc90c7e370831f01e622ba00ec18d16f22d9c58c86a70b862d441f0879f12521f942048635086214645bd801d16860e3c59a8893064618242949110803b00745a84519831a2de45b38b190d4e170c5a883e10f3e24a43f2840908620e3448e883f077229b4348912d094214649e789a3032241ea28ccb25171209f4107860487734e9496c8b250d9a3062194c92310ae24743c1830310da0a441dc83290e1a1c4c0a38de316dd007635385c307c21e7c48e892b08f61cdc22086cd003a0bc45928b0908b70eac30b401d8d4e170c1f0879f123a24ac23d873708821b3449487e5081210c41c6801d164a185c584401d8d4e170c00e431f88421b842e1878308b609044578b7305d212441e08875063e14045b741c3888e224a0c6c18d03860dfe9548a7a838749d431a418d96a22c6431a91e5277e4eb49ec80a3028e1a8c5ad8a4704a21a140c688591076146459281c3161106363428b350e1a06345a18b0907560dfa29ac0ef233914a62238b6e8a43003c1464515874e024a281c41d04820eac12c8d3a89ff485c57e44ef8ee214da1a0c81b0681132613984a59b4606a221bcabd0fde1bea219c3fb119e058420fc1fd03ad067e36e819e881f2ba45a6815716590ff687c90fb094a3e521fcd1391f4a129489f430b87ce174a154c58d0bf908669d686b908a2176c31d840303821e2c20f821906160aa21c5c68b036508863a883a925b2106c36e86e10db246f432b83bf0441086631d82190c1e0e2a1d1c39d175a05545e5439d82a2054c647438b8dba153a1bfc24919f90d761e8872907fa28341d78919255a103a19ac501066a14a21acc60901960c8c2c88447210907661c581d88553153c36e8359073a092c15490bb0d560a321a3c309083e1d4496c83a506a61b6436e865704431644110434390c6224219ac6891169043634883ab0df21bec2c286b904b21ddc38d810d19f90cbe1fe872907a20e9418486b90d5e2e8c12c835c864b09643bb430b8c760c9435c91f4856b18ec21984490b322e34341871b0f721b740d942958dc214d496c8a02850b19f45d78155179d03063c5842106160a0c1fc837f158e03c426480c111ae10da10dc25b257d084e06783a30436475c10982850716021c123936884ab168c385422b9a0a15f435c86af04b108863be838507061a443428254811b023428181eb03e22d2a0e1c233048a4bac13941898eae10740e083fb074a0ad4184830d0cca1b8c61d81b303120d0c5f3822b00520d1c144833482d31b3436d87b7070235e2071c22104f102360e1808d14e602f407f408d83ca07c40f585bb038602342f593cf01c646d42a993bf23ca4f649d68643028e028c38686a3169a134c44f866327b5038e07180bd09762d52071c62d0f862bca046c1c3279e07ac0e1808d236a154c8f280a3236a07c432193ad169a1a8c26993db113a2354277408d81c607c40f581c30a06154c5aa8b1116a61054046891d12562ecc3668723011a2494450892310ae24741f586a70f0a16ec9e68521167212449a488750a2a2d340b48b2d060621b42b685bb0922134c9a4887501460a54222851509fe2d342ea8f850a82051c19745218b761244269934910ea028c28a8b4d1f0a142e0b3873b0e65038e0e180e30ca646d42a940e383e207ac2dd81c32502154c5aa8b5307fe121c6f3863f0f0a1a8c5a685990e460d6c12b856d0bde235407185208887192c3278e6c884f142c6f542338dbe3122071c8d5113a234c2dd84910886038a114c4030bb6094436f8685049e0bac37c812703ad013e20e81c107fe0a0c0678487045203ac37e82a903a209d4027842704651d060b3873b82c61cd607880f3005119fe07880f30cfd1cce20e82eb16ae093410a4653819e194a281c1c3083247fc39643f78fba0c1428140e1826604d402080e08387070c10483f6803703bc00d43f783d60fdc0e192ad16051cc627580ca87ef0fdc0e181eb255a2be21fbc1c30e620fdc396460383ca2b922bdc57b0c051cc60e192ad03d61bfc049865f23f11cbe0f28af28e5b4ab472746899142134a316c1e515e90e668ff83c922564ab41cc43f7a2564ec41fb85db04a2024c5af93bf0ea6208495d85668ac31a4421a4549882e1d5c31644358a921bea1ccc3f5019e03ac6f0839e837f0fdc22486c1141a1a2422483990b32166c1fb8435037e1dc42b0462d875218b2352c4130f0a373a2a4c4a10e0114be35e8946881f0f1c5d144018a5e2a5c05a8ab6837f10040df43418f06152219ac34106690e5e20783968ca7100435244a98e96194a158c26105610ad620e84a8818b0ad4062439783020e5a232c5c908c908962c782248c0f0f7c30341c383e21c8c0e1472ba7562c42391c1eb0e4508661fe82190f511c8e2738b4a8e3f097415d467782a6320a321c58b0c86) (ReplayFast.packedGroup 6 0x6141a0843486b307ac53985e508f607c45a587170aa618240f88b4d0a9a17940818a7308f62d2c1a38191167206141ac4537948e154a29ac6130c1e1d7a294c1eb03ca2bba290cb750f862dda26bd12b09ad146e37b86f90d0a08f226bc4d70a3307c426144ef83d62d9226bc08d0bca11ec53940558a1e24bc49989351086206402a446389f2118a11ac30d0e9e18c40d386d9046a06cc345877489ab04dc40e8132899b04cc56c8136898707ac5a744a78db208d2247c48f03d62c72247d12b03d607c458f432f941a0cba1a3c721068d11ee30a863486fb09c41be8dac88f31c341d2877688c7034c3618ba703ed0fbe39f879d11760fba229c74b19e50dce27c837288932d0c5bd873f16e5110627c80d102650b7620880ef0a1e1b5449989351086206416e8237086b104456e439b89f20eac3488b7f05721dda1c0c75125b21ddc36c86dd07010dae37086f8818f17545c38741018e164a149c4150f061ed4220892f05261fca1a2c3e70f06247c26a4343891e11141cd4237846e4d4a19dcc5318c10c1679b81ad20750ad67a684751be50a4602884588107003c253402781060dac01341cd827a4a3a0dfc66f0365009e0418a0d004e46d4041802724ea10940e693b11b1a05bc15a81bf0322268c1488d29050a319c63f815919290a4614787910202404481087cd127621441804027839a020c3c886c1004e1144224816f0cb60a446438cb9197e32c4694857f088e410482690450eda1d8c3e69043209624e432c833a8523020c22881cd086a020c013865b039a11440b78449072a34a40fa8bcd17a22f1c2bf844720821dc481941cd81060dac0e64059836601646e14055882a1e1413e86d501de1fcc02a82dc8107020c1ae8083148e18d20e5c5d70d7e1e9438d93b5077a1b1431d831d13d206ca041c08303964ab45ef41cb8106072c95683ce8397020c9d881cb1cc200742ed91c727b2024c95681470e1a0e345fc83e306060cb442d88a308a5072e0418345255a300a0c0c3970e7e06041a14083810618d209fc6af0d72092c31e84268107113c182808303d23132041c44f060a118c1a2813f277e0f7c3439205028e0abc9ec870d0806113c2ed93ad01060c1402583e30396326465c8cc7197e32c41c88303081a05f43c28447091241941489072839704fc12886850dbe1be49ec83df0806113c2ed93ad01060c141a2839523ca04ac0938233076a0ce460b413fa75a1abc1ef93d9080607041a2878908f2108c9df81cb027e0f64290817088f3094422783050c6207a4660845f1961118e0f48c86868b363423183451815118e31a844f03d20c12229cc1f1846305c2bf84d6886b07d45d84345886a18d2066c0cd068910d602583ab0d222404128440788264e221f4cbf90606300a1e7cb0903be2e3a1dcc415030a1cfc9578c46868b13342678453093600a20bac4210d8a0ee40ba83bf079e0d1428d81b2879f1c6c92243b98c321b94340404b8806176c9db804a86ff025c21584788137026c4e2436f885e0dba140c28122590dbe2169100850310a48a6401d803a0a040e68329865212d4194835f8c8e1872194c09307660ca21abc4e501950ca653581e115c10c7e53f81e115e9073600e8c81050200741ab85c701261dc403183a90ed6163c89580cb032207345b28b6916c62cc459e8713030a428a0e6c5c701261dcc3b880630752163c89592ad071a0c7c1f98d11259a4a041e4832908be2bbc5b68b41039a2cca18fc4fb0df21b343d78435083202f484f831f078203940998e4318690c7e1af8b21063e2dd21afcb45161e2cfc59583e915cd0d5e140801d0126171c27d83572256163c3b8876b0752032c2618191168e2dac5bb8b7d166e2dc40c284e50e2642421abc0930b0e171a198c4e125864d22194cb75164e05645a2431f962e2bbc5b683e916650a0600e8281060a0c7c25a815a863f0b842784305803a320414082e9969e0b8622f8b4885030074140815b0b9e4354153c64709e10a0600e82810b8e1634065845f16c90a0600e84fb0b8e032c2c784e5086e18bc3b98281085e179a14ac6d50a69006e13e82f1003508be0f18af4838707b453f401b8daa006a02ac35f1bc9007602a801c831b1b841a9874d12d501569568b08803b0dfc00e8b67031a2de42e18b510c6a0ffc0678de703a22dbc0a3822f085e10a402a8b430b4e070a02ac29516f62d441178429085e007431a80cf07fe07440a38de716de06345bc83e116ce170c4c5804f164a2c24109889310562cd422387130d924be448e89230d220eac182892b10ae44cc5d983310da61b44319857300a90a565848b51045e10a4217801d0c6a033c1ff81d1028e18fc2cc8de716de2d9c0c68b790b8629d45a182f90b4e2cd2117c01d045e0a54153422f845e0a9e5bd8b51031a2de43e2801d0c6a379c5b780cf07fe07445b388931056118a117c18d16f2007431a8b511bce2dbc31f859914ea08bc5848b67031a2de400e863516a2379c5b780cf07fe074431f82f9166a1a1c449882b0e264814223845f05c244345b9876509dd08be5a18b25080e070e59a82f9161100760c68b7916a200743e28b7b03864f3c5b9845f1125070e5848b2516ce06345bc8b1916a2102400e842f0f8a2dec117842d0c6a1a9c1f08691054e2cd430483b116de44042508b8906de))))) (q (q (q (ReplayFast.packedGroup 6 0x5464a4551802a2dca2a7c0151685153600a8b7a8a7f0054578452b802a2de2294c0151885148600a8c5a8a3f0054626451b802a2c2228cc015184913be00a8bf889d700545f544e7802a2f7a269c015184d130e00a8ba0897700545df449b802a2ec2247c0151845114600a8c1e884f00545544405802a29ea1f8c01518e90fbe00a8c7087c7005466843db802a331a1e5c01519a90eee00a8cdc876f005463d438b802a318a1bfc3b105c9003600680190c1a182a1b6d03f08d6413a102c20520790d7635e8d4e8687005466284fb16a60d0c0ef8bc0868b22f440d8434868732cc1a1845f19850d0e00a8cc50b9e17742fb80150b1a331219dc5cd0be90cde3c6878f03650cce1de92ee864b0ce406542f5802a2e3a16ec6bf004a1c442a28a00855f005419d422989820aaa10cc015181507c612f80ca83df097c60241eb87ce1e0c1818bd91205071e55c8ac915962b342b8844701de3fda09fc0151805040e2e0871311620d1428f83430a55033613e833281830c5471f4095985200560f88014809f1d5c5034015809e00540e3872c809f00540e38552802b00543968553002b025405e81eb14e6013c00a80950142185406880c1165a08a431484eb1699025604a81030d19025639881ef012a29cc027801506da0f6c8d780c1019604fc06685811622015459c41ef83d62c7a09fc095009e29cc00a91af018203342c0858716221d5c13e8aff07560b72066c04f0b7a0bd204ac09503d62d52060c1ef019a0cdc0668095009e04fc73081eb018229a209fc553019b033409f81030d1d04fe10c80cd819a007a098c087026103fe618858b26ad02560f88095009e04fc00a80ff0bca0e2a04ac13f009e03fc04a84c2843307ac5a9413f81fe29ca066c04f0199040e02791f1002903fe6e38209009e03fc04a8528811b0eac192404f83de040c046804f003f007c1e5404f809e0234349401f803e181a078c06b031d013e02780f082071cb4078c08d14e5030e0c28b38811b03c408180c30119040e09f80f1020608649d8835d0f12179429481c1275a176c8f282af277d086609f810303d6148209fc0f1009f0824081804e81e3179431a813f01e20234227821881e304fc08181eb01e104fe081837f027e14621bfc5e506fe02341c5c2ef077a02121bfc10303d6153a09fc63105de0f1c1de8427027e367436b433783d61cba19ac3bf1c8d0c5e11e833482070c5c081872c866b1bdc37d86d907150c76207867702a305440aa8bba862f040c2a942e1878225aa0e5c8130869040e0e593ad0bb61e240e0854d0bca040c6e3865d23de471c9d882af86360504202410383e2072c22781eb277e051c8f280a3275a1a8c9ec870d0a9a17945a585bb07be2d340818334843307ac25d41cb839607ac25d92ad0dfd07963a689e8839707c40f58dc705c102560f58094819b4f0c00a4095802a025406691f107e2180a066c0150bca11ec0f88b2c812b025400a80c3a55a47c47274095802a07940e58553067a051c061809504320cf40b1816706da0f0435885d901a213e409b8229042a033424d86bb09960c7429f8539011e1a443ba41e5802a154c1b683c5067a051c9e184f90a9a1794061809504320794114c0d109f211040348136843307c45a641e58bb203440e0821502c6126c06684cb0bc60eda061c1f116a5013e6e38528802b079406081eb0186013c04692871b8e00545798aed06fe4f3495685768183013c04681eb018206969568b068183013c0f592ad012644ac1d48afb071a0302061c04f03d646d49d983170186123c598865f166d030e02791b5276602340f580c3164613bc32f8b768187013c049838d23f6105c9d981eb255a03068fc81a515f9013e0f581f11696164c2f28635009e030c1578b5307de0abc5a980c109ce2cb2061c1f10b2607ac5a585e50c6a0c5c58f8b2d04522c4410c8b530186247440883370aa210d210cc1f103d62c7c02785e50c6a164c18b8b2d04522c4413e83e308222d2c04691e50806176c10c80a323ea064459c86a3030a0c0c2698ddd10f60eea114c45109ce2d4a027c5a703d607c45a58b550b26179431a822916a6013c1f7cb110a364f6a027c59303d6013c6f383ee845307c42c985e50c6a07ac20182291a3a0fbe59c83ef1699169e0f581f10e31139e06783ff1bce07445a6814701290dfe2738aec86730dfc19c452d8b8214b22c9c08d098503362e880cc879f393c1e7457b8b82169a24bce65092d13be04684ee868f11341a345038c26140a2b7c4090add109e3a484268683123c6334317862e0d022bad1d90e110b1620582c4892f163c24b403d807a0002279c3c120cd110e730844308a904ee09d8df5054213ca09dd0cb0276447228ec89d11621472275c0cb09d615ea296c7130d9249b4296456f882a1044639451b8aea0cda1a9c4f90dc20d4c3a3851a86d71b841b585730c821a02200c40115bd02562b780948b0f16042ba8b4e87e30fc418b83af252a0d021f7c18507dd15ce37086f680df01bc628454f96ea1f245a740f196ee1f1c5a740c38e562d2a050c28901e2126c06180a08a6f2b5c04744d7a49636d225dc4bb16aa1f245be434b8eda0d2a071c08901c50d6670e89a08683135c247912b03d61794539855308f6182429b81f116962d345a9850106b212ec5aa83471672) (ReplayFast.packedGroup 6 0x92c3d48311077a0e0c1c28073031d00be017809709f6005c37c4187805e171c04b402f803e0a040ab86b90d5e025c0f986bf0d8208ac12c832f0caa005c100802f07524a940c3402f9b1a00ba140c1570d721abc0f98259002e023438d824b049219d2100c1570d721abc12c801708b636340ce41f3812e17340ab86ef0d0a092c25485a30bf5061e0b7818301be2a6c818902d205e3dcc3d88400805f2af400e816f0d4602440c38183038e06e47838f01005e3c120e3c0df1eea3bd481c9033090a02b20c3c09101be00740b7818701f23dd477a80790159061e0c381f31705061e1ca8c05170a2f5c60384af1811055e9d68465002e1bcc342868b0b9a3fac8fa871b0eda0f040d980e18d4202c62d285f8802f1e4400b81f8812f3634013801f0875020e041853f0b02055c2f340838c8202c424d4017812e17f400b86e90eda3faa00bc0cb01c2163c00b80251fd62af404b833b09661974070858f002e00947f58abd012e04749ec816f003a0cec1b68187050a05fc041418788e2119c82140838906020a086c4b30195038604b833b0b1e005c0128feb157a04749ec816f003a018c937810d0196064407082850a6e11f4217814b83be2ef2070c4e502fe020e847846b2105005e04b833b0e361c943b88763056a163c937811d0f12161437d81b304021a8c35f87a3157a0df40cf8007019612cc048814b070e020c047801700320a3438383d90126108a041c00f0d6a020c070414b820a19da04bc7910dd61bb41e88d05275a11d439282b5029607e427a84fb24de16cc0158455015a061c3b8801d02de071c04b8339060a04641508344838f29c467e8090830f1bac9d6879103f213d427d926f005602b468284750e4a11542d982b507a21bb40c3801d02de1a0c0c180af073a0bda0a5c4750e361c9415a86eb275a341437687891b1a188c2e684f509f649bc8fa802b08aa0efc1de83c3015a052c0c38a9b07561df43ab84f101f6046455981c7050210a421793c88297163434e40ad815a052a0d8c09103611a762f887630ee20e0c1c282010d3a1c12311c0270dd64eb401c44758dd611a69d68feb08cb009c01c42b58e4a188a127c6850eaa1b7c12786748457163c11540658e4e163c68284651cf601942fe405d80ba1f4415a80ca830f061c234847522111ab60f482188cdf0f841f5851e83f319bc35886ad003a07e4227853e83f3007473081f90b751ac620286ad8cde14aa355c33305cd1016337802708091a5e4ce83168d031b340af466f8cde1a040f384268d03009c04983b309a519be33780328abf1ddc2af877e8cdf009c0f4834288ff11fc2f74607a552181a0d8c1b100390ad615a84730d0114de8138471205511f6826905508fa417a12ac41908720f0404983b304aa14dc27d80930bfa1dcc91381368a6f011c29b425581260ecc34b841908720efc0cb91ff06aa13ec2e38c810ed61dcc3b8858f03221be437d86df04aa0074065836d09cb120c27286aa890711c4337436d81f20db212ac48304aa08f2355c17d02fe327234bc419032e47fc9b9816e8d2705bc2988ec0836305bc0d843138b9a009a0c7c6ad0626063a346c41d25e502b6147868d110602b45e1431d8d2e12843734151863a05445d4468fa1f606bc813468d815e220a341c68320ae11a4821468388ea1a0a344caad264d1a0e235904084af095c2fc446da25e11b479845f787260e542fb40b98ae2164c2ed80b90bdd15de342868b066d0d0630b83410bad02c60a98576815f02bc058807c87771e143c183ba855f0abc28f433b8bba163419d46818d0211c47a9468188de0ad233ec1e907dd0ad615a84771be5073629c81cc8cef0e24259465d820a0e22259c65d08e212ca337d08f08ce421a331c1e90cc51996603839317fd198e0ef8bb88cbf07d417a465d8966119c2398f3e8bbf03bc8e184348adf15bc0ee44c38b3a48221b7c5cb090628042d2936485030dbc140426f875609ba22fcabd0d9d0d1627d8aae80fb01f457142a9907a1b2a03ec07d03d22e5a03ecae300fa130c2c7865c80fb2e741548b9f00fa197c5c8407d95c605fc261845f174a177c03e8737068a224232ec5c70cb9117e57184c31732198c5cd85cb21aa117c5cf466389862e642df849109ca15540f38b9f19022a0a32fcb9d15c60aa45cf84c301b22e940e28b9303020d545ca42a985522b8c26184fb0cbb079c54142a98552130a306d0d50cc106ee097901303750c6e1e1909e83ff0fd40ff80dd0635109e95684268c070e4418187131af50d06306860301720d0232dc04300820e7a2e2c6170a9a171430e4305860a06e40d78efe8caf46bc01c465381de185a327d3ab0b0d190e1fd83488ba7191432586fa87c70f8c22385d286b31a441ac444981a61b0c9e94015802a1122320c0151a510fa600a83e8804f0054013401d802a00722f4c0150bd118ee00a89ae8c5f00544d1462d802a357230ec0151631186600a8c328c2f0054592460d802a31e2305c01519a5181e00a8ad08c0b005466b4603802a31b22fbc01518fd17d600a8c9e8bdf005464c45eb802a32a22f3c01516dd179600a8ca28bb7005465f45d7802a31da2e9c01519b1174600a8cda8b7b005466045bb802a2d422d3c0151475164e00a8cc48b0f005465c4581802a2cd22bbc015192515c600a8c868aa7)) (q (ReplayFast.packedGroup 6 0x3bc0698b1b04fa00742258b7703d62cdc1a68b0c81a7034c0e3c54d04aa071a069c311003a15342e5831309ee034c46084cc862715340e3c1c7063d0c46361801c860b0ef49a642fd822617bc1c88570815f1bcc057802a845b079c00e422b845608b41158bfb07222fba167c907077a4802091c12305061aaa134c2690a21027604e82ce85ef0bdc1a7807b22d50bde8c8884f22c90bbe1ed873f0bdd0b867dc807b1f590b567ad807b1e8d0b3e25c849c859b0b5416682cf059641b2166cfcd059a3f4a16ad06b20f20b547e7423f8b1e4d8a090c27d086a4ef42034111800208fc09081111dcd06fe3bf877d037e1be216ec50f0bad0b662e887c50bb50ad605a86a709610aae03985dd0543191c33041bf8e0606fa14fc3c919de0cca09dd127069e448201ec03d052204ea058c59d0161032e2bc80ca852711dc065429188de032a146c48b019504be184812e85030d1428f41eb881a07aa027c41d009d00361ff800c810b0214019415182a2103a12fc2ab08bd095e3108502823b0d0c569409b823a026a0b4c6df02d109461f58292831b10840c6424b866e10fa116c39507262fb2115c4ff15fd08262e78fe7008623fa0f9c645052107b627893b101cd029e278909b01cd0086010858d0e9e07ca010c021045607b40394021841200842dd8571002e164c1f38721279e029c2f783ef0bb61c4c116422ba79e08aa122c5bb03be12ea089c5f7022508d605c85ba845707e4104822b046a18d40f491af003908d610483ef041200842b883e70bc229d405385ef0bb61c4c2dd822d86060e440be81551aaa10d2115c02700421784104822b0b260fbc28f85710f0619bc13e8a75014e17bc2ed85bb0606350c3898155072208b2115c20905de0ef4115423383d214aa0d3c6ad0a3500861048021034e0ec411982ef077a08ac10c423380420824019422b810a08960f4801c840f19f430b41a785de0ef41e381a7061a1d3c10387770c62129a103c6691c3a1c52102c57f019504261028fff02123d32102c1211dd90806278901f01cd047e14e863905960bf4425884911de03f408f41ff875634820f9c5dd04ad01e603c80ca83df16fc28e41d989da032a0e3c01d053203442e785b106bd06ee95281e903be2a2a0dac1af0346406a00cc73505d500460088019011d055e0ab80ca83671654065409b804e026a0d8c3130b9a026a0cfc5ab0a1a1c3c01441878c9649aa0b5c36506c20b620abc46d08ce11cc797412f874a37ea089c54f071e1602070c5d326bd03762b885bd08fe0f6a056c65f0a35026e5238038812f111c0654073884e00ca032c7910809012e1fd81d8805f0ec4838402589ea4f72010c58d0469007e27d815e802f1e4401781f90b9a007c00b80630ee2025c010926f1cc21dbc95693b1023a110c86a809104be061a00bc021003e1e4401781f924de04742e68017076a1a4402580251fd61ea44348065044a125c2c7857d0bda141c28484e900e6151c249816b008609ca039c5af1aed01963c881f90042047404b8065254a060a032c791005e07e408e802102de005c2e6804b0f5221a47f586b9004a007400f83b50d22025c93780650b1a1dac22a84f10226064403984a5013501ce06f8073015a05fc77740ad80f2100405684850342406a056d04720961ec482640739eee3dec2428ed280cb1e440fc804b1fd61ae401284550f2200bc0fc811d003e0ed4348802102de1a0c065404b805e1e440fc811d003e0ed43488021012e49bc00b87270ee205bc02582610de6057c35f84bf01be097c2cb80ad1eee3de47bd829f1da5012e3c881f90b9a007c3b8871b0e4a005c025824b036647d41e080e080971e4401781f9002e007c3b2811d076a1a4433a4021803e025c3c8802f03f249bc08e844f275a4f64025825107be07fc357871b0ede067c1da8021046609142644021880607043c48020803f025c00f807301ba1e4401781f909ea007404b926f023a17343c4816f012601940ab812f0b1a17c40d886a30d721abc0038191018202441be824500da092c045871b001e1ddc24e83a0836301cc049806502ae005c37941578f2200bc0fc85cd002e1bbc342869123ea0ef4170412f80e603743c881f9023a025c27a8017025e28140d8412f80e603743c881f909ea1dfc39284550efa42c4049811d02de007404b926f049619cc67e809101f206d40f781c70856081206ec79103f21c9c2c78d050dde1dfa060c12f034606ea032c791005e07e403984f5003a025c08e85cd002e03ec86a806509e2064404dc16f254a060c0bf901d09be3f1a039c01702be01ca010c423013600846a9828d0181026e06e809a80e71e440fc81570b1e173400b80730bf60b7422a8abd16ba3faa0c0c1e9154101ce0c0802f0f2207e419d8191012e055c048858f24de04742e6801f0bf605bc16e801d01be04bc039866483031e4401781f902ae163c19d809724de047484d8e61003e00740c880df02de01cc6108bf3183630740c08bfe830f05bc06f801d032242fc2cb80ad1ee1055e3c885fd03f1025e3c881f909f617f43c881f909f6173400b80970f521db437c40978f2207e427d80170df21e440fc83bf0d0a1db43b38feb04961c2c2d1820680e703e4039817f02fa3002039c601202d00be0ab86b90d5e096404b85cd030e00bc342876d0ee6) (ReplayFast.packedGroup 6 0x13ec27c92810d5a007202cc4910529001695684fb005e001437686eb09f6022405c837f01aa016431a40d5800a1bb4375808901720dfc27d802709f203dc291821f04b607c42c580d5025a21bc17187570aba34c207bc0050dd613ec15d80d5819e18d205cc12b0e3d022600286eb0dda13ec01389f1011202e4094812b02460d7415d855d04ce035414382bd07fe18d206ac63d063502e604489f1000a1bb4375827704e619441d5821d029e070406783ff1bce18fc0e886990666070c2cc92bb09a102264f884f9003a001437686eb09f617a402cc027019e379c06a835d0576164417e826701ed001627d84f9255a0014094812b003a02241238de700b202e42c882f517a619f20cfd2ad0c6902e6002812b04c20d7434884fb004e0be46f380590b2203da044c2eb04ba0b3a02cc005011204a4043812b033e1a441ff82f91bce18fc1888599257615ac1ad86f2800b13ec017869106fe4ab427d802709f2001405c86f30d461af43598247029201640fc814506420a8c18182591bce0b6212cc7130cf2248c42b832d02aa007202cc69100b1091e956814f89f613e40a740598756023402c82970e3a08dc18a87c5062d053e2f4801c81731a441bf92ad09f213ec05c81f10c6a052612f80cf09020d7422c40b989f213ec9568005003a1a44013814f01720eac31a8de7046e052414b40b98172162c06e414f803a1a4401381f50442033c1ff8de70c7e074412f85910b3616642db832507561dac3b881f90de615ac14183e10d464aec3cf86a9123a0d0449582dd0e260ca2002c691255a13ec27c838d0c36052413b827905ca00140f8856d071a0b9413b8027003a044c0d782470c6a0c941ff82230b2615c411b852d0bb50016002842d0de60f6c35186b305660ab4003801d022606e40d1825906f63c4c3d88f148293186c291814f029209e2197c3db0daa0fba194c50f0aa50c862a987c50ae10c7e0be8144863709c43128d610eed0c5e1f1860a862b174404b83ca8627123c04b8450862304ac0e842fd8b224d7c0f842dd85ba17420e3c5710e2617042dd8155022617bc0e3860285eb0814065860485bf0d5c882418d831a1a6c1b5402f85b6371c01742db8c6a00840ac82d783be0882017c0210f5e00bc0f482d18c8e16f2164c073056f12d41af42b5845a060400e42a387ba0f9c2c942979e5e2f6c89942238baa4aac20f41458bde1f142f541178b92022c0c985890a85018637682970252051408b8061109e402a030c2b5054601ac09580611faa213c7de822321a10ad6427912480c304a4151806102020b2c42791470cce483a151c84f21e108c61828dbd0c69045e035812b0252442c7fd8fab21be45a4862882d24320dc485a8fd5022e44d20a2c297025604a40808671265e0a8c0a2884f22163eac85a82312269051689291691f7a402c868919f085e0512151c2610989051608080ef02890a5e0948297109e2ff2030c84f00c2402a14bcffb03b64222113c227220906960d2915a85073da461c9176844f30e4793401f844e07a414b828326e6187c336801709f64e742e7863f189632dc65e8343012e1a9c2df835722ae4d2445089250d3e1c3415181fb07f60e941848ba3003e200418e4297844e0a0c27d93730c3e19b40c881e9196e32f414b809706ae420a151ccbd06861c4c6424283a6e6187c33685c70b9e471c04992ad22561dcc343937905050a5e0be8c96850713ec0864227832a00720a5c1e90295084e0528efc83f7173c21941cf8ee60d2a0cac4f7067a03440ca41b1a10e30e478840af8a4a1a547a44083886e020c27d818301060e8c55e87ef04be02ba0b2cc8102ca0d8c31a4165874a05920c4c0cf0a5e092a0b2c5d90b9e00740fd836302ca084c356416582ca138c2e783630bb200742ea81b10b6e07a42c382370b26147c353872107b60624248934905be0fba0b2c1fb0bb206c4184822702ca1c840c4856082cb0fec0b281cf17d105960b284d4844f0c240678213044e13520fdc5d90b9e007403981fb06c6181a11bc5db012e161a117c56f046e0b5a110c1f70c69086e3c2840b125e24c449a87f310c220641b382d11bc907de95682f483d744ec427912e83cb170c25d84910569071e2f7851f081a0c0c14b82a30911044e08982fd0b75070e310831513f9069661c8f5082b300740cb93bb034a0564194819682b34ab40cb8255004a2be41aa815915f9065e956851a832b172c657402388320a0c1f992b10046329418d8da323b20adc190821a82eb1ebc081c025005e4eec00e402f804a070c30e8175005e00cc017807303c214fc6d4851a805f185c13e80210aa2009c295802f0836065c2c0865303d608842a7402f8b7600bc2c0861705e2009c295827d082200842a8801d09f2194c0f5854f0ea2128c96c8195062e1b3422982db0bce18d44208501067a03440a38102805f185c17880270a560fac3c1827d00420d1c0c8854f0c5e194c21a82c9005e146a0bac01d06a600740ba852b084200842a88073006613740cb83550dc24ab42c0854f01d225ac13d81ea8387009400e81c3077a106c04241c3803a070c22481f703ca13e41b9869719d5070e32b801c804b070c2a680250039070e0698b550386153400e80d316aa187c11740d3803a034c7308b7c81a7034c5a385151619034e2a681c71652))) (q (q (ReplayFast.packedGroup 6 0xc427a801d03be00cc05880f5004600342718a97151e2a2420a849102fa077440b87e109c2191c36a8661150a17744059281213e07140c180df078a1a4c7bc40338196081433085dd10160bec54840238062028c14c84f5003a003400284e300660fcc01181df08722a5c5478a85082e124436a80ab1511008e1f98005252a47643758022806700c427a8005012600cc1d98aa48067024c051829907662a6405a8a808063001427e807303ce078411091af0c3a0d54018803305e64b02019c00500e6079c27e8e610a56078411091af0c3a0fac00680d3082a03a41dd854f00624b0436a827d024205ac066400d801a036401c8005006500e606c8031800a02f401c402780d6045a006c00d000a009c018843d21364a1c366803f1016191c053403f89ea0014271822d01922a3c54280ef152a01f454880970b7e124435383308063009c002800d09ea00b60dd801c804f001400680fb09ea138c2e780991b8e15b400e81e703d22b2c55c80ef0922104401383fb0c120c8c46781d7159a051c05180970b7e12b40f78d731136204c9e581dd0cc205f43908ac4804f00346e3800509ea2b2c248801d0b9e005c560811d0f06170c8b88acd0e260554029860c801b001403981e10442371c019400589f2007427d800500ea17a2002c075007e1e0c01884fb004e13e4002810109c6022428f85870b861a9c00680610bb608dc9a488a1124a1a7c33c870d06420fec00e802d02fa17bc18483a506b201da016c4f909f601d4006803f000a022428f85870d4e018427185c3046e4d2444d83db1022379426f84f909f601d4018800d007e0014044851f0b0e1a9c03085db09c6170c11b93491142249433c832111361a7c1ed841506461c3449580270f6e1cdc0388777076200b2038c6ed0dde45ba030c00d00ea13ec04484f90b0e124427180ad0b7a162c00e806107de0cbc10c80ab0d2207fc2f7406189f201d404484fb003a00341ed84150c1215c401f80050a3e161c35385a70cde1e0c01882c300e201840a2811311362284181817d10222174492886d1bca0da41b3869f04fe03b439e8921022902b603a808909f600341ed84150c1215c401f80050a3e13e42c386a70922170c01884e30aaa0fbc0388061028a0bbc44d818510ba0da400e409d8606096203ac07509f60d54956813e80eb02b403a809d007e13ec27c801d016605f41a883eb0f0644ac04992ad071a10d409083e9058902ce205827d07d61e0c0be8435102644ac3f983030aa502b627c801d09f6077c11080bd255a13aa03ac09d09f613e400284e30a420e2c248801d015a186405e8074815b1b5405583550a5102ae0be85de813b13e400e84fb1b8e01d60ef81f6807f13ec0fc403189f607e401884f9000a00fc080809c807f13ec01880050cde1e0c01f80750a2613e427180890b0e169c1f784910b861a9c9d5827d123a249440888a103ca12c430480b3015615c400e8411086a21b443a817f02f605e41fb408989f2089201fc4fb006213e401f82250b0d00fe27d81f909c600140188089044200fc9d581e3124a22840f24089800a13e40188101011202761128280811313ec03a81f90d4e4eac49288a100c3175427d81f90b86138c2489349096211140518f8503ae1d041de83c1025a0bb437580608063022427d81f90b8601d427c800509c600c46e38e8d014602f405686a709324eaa018c08909f607e400284e303ee00c42e18491100d022627d84f9000a1484044809d06aa17d204ecdc70796009c06a860a811313ec27c80ce80eb13ec27c800509c600bc03a80b903f2022404e83cb0a42033c06ac3eb00aa02f41f8409d813a13ec27c8075017a033e0fb80c983be007204ec4fb03f2170c271800509f200bc04e80ac81730d5403a40ad8716148430c8059882a016203ac4f900ea0072044c0ad0a5101d60028101011213ec0fc84f909c607a42c382370b8601d2056c5e50bea170404b8074813b1a9c9d5891d124a24ac45082dd012e4d22044c1e9050101d69d586a7033501c627d802709f200341aa807100ea040400283bb044a01de27182810b0e164c11b85db0b861a9c24884ab113622849e589250b7a19e434f875708f215c203ac4f900e20d54006800509f6009c37787ef0d221144269802d06260c1c273407180e20d540a740718baa01c4093874103a501c6038841d0d1a0b9c17683190db601dc03a8505025a032405f86b7042a085a03bc5d50256074c0b3808e80eb13ec00685e30baa0704111812d078a02749a081fc80e317540e0800d09f213ec1e083d705120a2c24e80750256049c06481d50446142c12686ed00e2178c298853303e101d61e08dbc80e31adc03a400d89f600ba002c00d000a02b4095806d00e20ffc9bc81d080e313ec038912b00ed0036006912b001a01de1f980ad0256001414f8438801b13ec0068071800a01da006c0ad02560f540948089000a13ec27c83ff0622379c31f804300e20074047802f0b36166400689b70732033c17a85910171033e31f85990b360c340b2856b08461d4c0c440b9936e14bc01783d50ac619f45e986eb0dda1574199833f04961d5498440ad89f2007427d800508a2124404484eb09c600bc04a86d5015a0fcc21c84170bbe05f409f40ad812a1b542098027005a08648ce80e5025a033c0564089800a) (ReplayFast.packedGroup 6 0xd543564003807e01cc00280190ae6000c05e801b800e0f3a00cc019007e01cc0028007031a000c05e83ce80330d5400ac1a7000f1a4400c80150756001c12b824104e2093c3268052800f001c212803f002a0eac00c869100ca00843aa8249003612841be814d077a0212010c02100370064361801b003900860038425005e01c41f0803f00e601dc3e280150756102400c86a30036007430b861d057208f413e82f108a6179c2e0879f123a18d4408883f08820394117401b83d2001e0038015a55a00bc0014007833e0eac00c86a3000e1a4400a830907f6006c20e8257048230ec46f826e803700fc0328073002a0eac17c834707f6006434880050df21c0418e824907360d245ad8270802b1a441d5803f00e60b4c00c86a30ae216ec032811d002a16f442385db0702175422980050b0a006c30782490046023467e853b0c6d006e380827500c1005601f807300ca0eac00c8691000a00843ab80150df21ddc3be858b0aba363a00cc03f00e600145bf40158eae0eac0278241013e0c3c2c187348027118433f8d008007006c2f783db0b76004c00185bd01ba15642ed86090c69000e0d3801300360f6c2dd80990c5a000c48e88111256379426f87b4800718d4009801b07b60054038803f00e6000c00c858706ae4eac03780590a3e1a8c02540198d2200fc0398005020e112406885d90d4619bc03a84cb0f3617042d5870d092a176a001c691007e01cc00286350026000c00d83db0bde0054038805d01a20224337851f00ea01542e082070bb600a42c581130b5e00f4351879b0e1a031c121801881130344348800503820ffc361846301ae15d407f40758bde00fc039866f0a3e1e7c02a86a3040e1bd401486cd0ae20c0c128405d807e01cc2c3814900b901be01f80730b864eac3cf851f07ce0be42b8405da756147a009c01b05a201bc01f8073000a01940d386910b0a2dfc00d8071077604cc09a8041010e18d402e8441017e19bc2c384a10d96004c1ab864d0c92176c000820d038d01be072863500360f6c316803f00e6001403281a70d221be436685bb0132077440c89350f6e1cdc2f78b210b7a204c2c28b7f0d4601c402e851f00de15c430a83b1055101be48f803f00e6001437c83db00e219e435282d901620fba02ec03f00e600145bf86a30bde01941b982f91bce044c2b885db0546027200dc015085e07a400d404b890e081a00dc01d007e01cc002863501a2006c2ec88c10a9e01c430a833d088213340898581028e1d04037857b1609006e31a8015085e006a014c0a10bb20344321804b0762058404380288037017401f8073000a029c0f4801d0c3a006c06885d9040e069c050806f009603cc098406f803a153c038803f00e6044c2c0806f0bce189c2bd406f807e01cc00e80a101a20014400862880bb1b0c1124015807e01cc00281a700ba00545bf8691011216ec04c806f21f643fc83892e90322157c324802301460f9487c406f802a0224089803f00e618d430a8074802b069c038803f00e600541f083e70cde0fb42b882f9044100560d3803f0d22029c02e862d00e201cc00a85ef0b760264037891d015624d440c8de50c6a039424684410c9e147a055c7b50f661e7436687370b7a1bd4351879f0f36170438680af0bb501be2dd8099102224ac05584350f6a41d410386cd00de4814347401580ba07a40d38691014e18b4038801d015a21f443f892b123e1ed43d986cd0e6e005437a86a30f3e1e6c2e0870d0bce02be2c5877a815b18b401f8073086211ec08940a780ee0f6a00cc62d007e019403985ef07b616ec1228571046a026406e82a3060617542828541170e01440b180190436081c3a082311002042a00cc03f00e6143c3da82070d9a006202ec05d071a069c3168071007e01941dd80730762029c0a2832116fe1a4415183030d461be4366808907b616ec12280991a6616f405687b70e6e02bc6f28813102e215448f830b108619e413d82d90b161dd40b4870d07de0cac967820f01d60aba057c30316fe1a8c03880e501de0fbc18280ae8163162c0b440af807e01941518073010a200411182590bb502b61ed8303007e0194151807100e624bc49a821b123e20641f7867903ba02b416c40a7871a069c3168071015e16ec01283e1086246c405340af834e0ec402e838d0c5a00fc039806503d217bc1ed82450ae208d404c82a30606029c49a821b1032081c0ee80ad81ca0c1440082228157204449584db03b9029e34087b4813305f42f7405d834e098c130809925d2064402e810d0147162c0704099834e098413180710132028c88c831f20e9028e04c81e90bde05f483b828d1e11026603885bb004a1f148949119051a3cb2044c0710f8a01de0f4854c80eb161c3048323046e0b7a038c03f00ca01cc119834280c309041be402984ee038c014402b808e00aa01fc1e7007d014e1638268807f05d401f854d002e14ac3e281970b7500fe00e81012552195c2ff83f5213e171201cc39f1d1a4aea014c243005100ce05781a4806300740ef82c9151d00ae0268136804716140df400d806213d400e81e70062001415b8355001a039401884f5003a077c011800501de2a14940909f005613ca006c00d006200142c682a0801b00c427a801d03be0014019800d017a0bec07d85dd0cc2064428b400d800a)) (q (ReplayFast.packedGroup 6 0x1494786406b8d2a2f6c847406980d2029434a8f6080d3460c5ed8f5080b301640f54047800a011c113405f800a017c0554067815a007202fc5250161016629280a52265011e29286951e4900ee0598f30807306b40dc9034806f00fc02e93910a72130425b80bf00a2050447f816c804700740dc81a31dde06f480c8023202e001401f803701b61b1c6b54037803a068c0dc8eef0046405c002838d00c2024c0134023814a14940da921d2029002605285252085000e1098ef88003000c0008009014a029a004c0010072000c427800522f2002489b81a3035e017a004c00501220984133910f21c242dc21786330a963ff40d480411f5a04640b9855a800300e40018037008e00040118091011606a4052806b00da401c8be909721da0bfc004803b04ce04ec866829d0a7900ee01b81a32285000601c804700764d8c004807f093e4ca40338003014a0004034913d00b2400403d81a880d3011c0d781a320a6424c0e6811b00d6027c92f40598562439488b810f023d00ee00180670a7201a402c8513007206640d780a525f6011c89e918921260e24158826724be439400080f1222e0c9c01d80b70272207c41280fd100643140ae9001039204947d94069814a414a033c039005a014c03f4039800600dc051801b0072213c5ed8f46807300b401c404580a64e4201cc4bf00124ca41148bdb1dc63c74152803900a23c1403081c900fa014c15f80828073014c22b4003806e46440018f5f18721a548b59181007e06840d6909d20ba073429c8051027a08a447f4003808a000c00291810a4a45ac02380b926c5000e022803723220244033916b0a4a029c02e91a300724274035829b155a41740308fc1035e07248a49127085e046454583ad074e000c0c14039833241743ed80690071019e01b9191008e4d8c92f8539213a066482e4045808a4604292916b008e019c0d484d92019019e033909d008a4604292916b008e002401b91910202449c038905d0a724e44994849f21a6068c8a480c721e6047c806807b824a0212038c06703324272033c037232201148c0852522d64bec8d08047242201ac92f807100ce4172038c53904064e42033d127020200240a381af229209847ea90f321a60a7401d80b70176208c1659279201a0c0409281f500c20aec03e404580120014033916b00e2427414d806b24be417455680451f82018486981c9054a1a2403e4071800a02440cc81a320ba45243ed808104ce01a4879912721a602a48064067800a011c92f81a9213a00e60ed900c806f15b40658023006e019c1a7829105ee460402382ff011601ac2b380e700720802033c293069e3d7a01bc56d00ce00dc149829100a63d3a033c56d006e008c048826d00ce15b401180cb00d6159c0738e6109e1019e2b680230116011c0334037804600dc065807b05260b543f7807103d901ee048921d04da019e03d9137035606dc02fd08b0536412a01bc023019a3d6c048921d04ca09ac890916521da433429280670cce45f401b881f01fa017c11d9007058636e201bc14304220b841478c89006d033661c916503e606b482c40ab800a02ac88940c997b6029477c405b9a02131c02d40c780da4d4202dcd0100b60e1a062c3ab032502fe2da804900330f1400c40bda11a149484a40b9805a013a05ac01f029502ce0d78ef88163441405291088143028482740af814a421a056c3570cc502ae4279104814f4604427915881473d6c5ed91908143213c81f403183b20d5c01840278376056a001c0270005007e00f8002813f07ec001409d832a000a04cc23f000502561048002811b47dc001408984aa000a042c36f000501de261800280eb4e740014073889a000a038c45d000501be830800280c7018c0014065a59a000a030cfe7000501762f8800280b3162400140558b1a000a029c4f50005013e2fe8002809717ec00140498bf2000a01fc5f3000500f62e780028073173400140358b96000a017c647005100b62c780028053056457781e3169d008e2e38002803702945ed8f4e8033000c00c83cd09ea13ec21c802c8033000c1eb83cd0b3e075c0ea80190c1205842c6822900422c0427a857709f60ad40118c891ad64b1c00d4023876203142b240218042000a00cc0030b1e167c0eb8229079a0754024800525761a1c3ed84390006006400d802189ea007200dc01b034201e41bb8569036100663c783cd07a616b43b3877304160e1411580188037343c4278d02803333fc61c8e44802b47ac0014007a106213c8474003802a000c6e382da80070064003851b000605dc0be8549027d000e8958007012a0d5409f800309d600fc039851b03be13bc110839909ce1a940e54019800e00641aa813e803300fc0398019032e006c06580050df2000c1a8863b032200841db873f01261da43b99096804300fc039800500321be4001800706a2094c0c8863b032e006c16680e5012a379440a8861072e44ac277401b800e146200cc0070d9a00641aa8093071a0ebc09f809507d20ee428c40198006001c00c8417237a0ea43ab83bf066a0e0c0c5891a8033006401f801b0006019418e803f00e600741cc82d68037006400e912b05ae00fc03980050df6000c0038093097a1dcc2b392e900720e2405f80350269006601f807323e2006a001c003032e0052001c0070006) (q (ReplayFast.packedGroup 5 0x2c029809300aa004c15340178d0e1f6a009c00b0026027404986910339004e00c810d00aa006402c8013000e005c160804a802f015404982e900260064003805900aa10a4082805f24bd004e0098019001600d4049805500ee132c15380d1010e0672009c01302061ebc0bb800b0032024c02a8017155a0104068805f024a023c0af8059005210a42c2805b0185005e005801900ee0232009c01903460162005c6470032002c01580170066004c05e803b0ece00740498055005a007c018803900460e4c21583871942327404b90728073007c65b8cbd177a025c0a99014806741fc292907c80630154049801f005a332c348937880470064049805509e2008c016932f04ca015c0e782850cd601b2011c157006610ac0234017803a024c02a801702fe007e00f84f0802f00740bf801d012601540a54007800e149401c40138056006402c800b003a068c0038031012600640158059001600740d18007021a008c37c86fb0b0a019c00b804300aa00b403280750d960c746e5853500264de42938686804700740d780228017002c015c0050055012e0d780088017002c02a82c10016007400c8093005a01a402c93590096073c030806d02a20e8c1fc842f07f901b681a8525206501a6005801d003201540d780090d221972025c0410d220e22005c01d0032055c0158137026a002c0d781b2806f00b404d93d902dd00ae0498055054d00660258055005a00ac01b801900a6007403f80c08033006401f805d020a4d7c22b8613096e16e2015c02d00560384026c04d00a20182015c093004e00b401580e08097024c2d085a90382009c002804a807700ec8418c391e1d00ee34a806c807302bc00340259e220294787401b80aa006a001c00301921a54827401b801e006c012803b00390096016800f0102021400d806100fa00e41d49211074a03e403880028037003c908808b010200e41bc801b00fa00b41d4806906ea1dc4042807306a24ca402688eb26be11a426b862b0c1e184437382c3004a060403c81090222000c32c867b11c6238490c80fd016e08e47904039805a003c040808500e601f4908808311d61514234835500d200e4012c02516161f1457f4039807207640c04083805a003c04080852422018401d801d1c42020c00180c9037240e201dc077006a02242674039807200ea045c00f0de202260828098810b4ca40e6811b07f604ba039c0730101006e00d91810d2a3d7a040c055032101f60079211005a01ee09b804d01c1003e086838900f60104016800f00220e2402080950339003e00780890999002600480a080f7493c086407180f22a840fa8a8080db) (ReplayFast.packedGroup 4 0x300a600740f3800d007a001415580010091000e0278001805a002c3b98001000e0064000800b000601540ac802d000e1dcc03d8027009a4d8c37d4003800e00040058773005a002400784571056005c001400f8012001c000800b0ee601540168035002a01ec0079363040205fc009400f80a2000e001819900250026003800100161dcc0168018800f002c02a801b000e02441d982a6800f0154003801d013a00ba003c055001202d400a800b00021dcc0bf80068013006c000800b0ee600b41d783b30022002432d817100dd0026007816f000e0664004401b8002002c3b9810c8033061c37d40178002002c3b98055018a006a00ac00100161dcc02a8fcb0035004e0358024800300fc002800b0002024400983b3004e1b1c03080531ad5000600c8001005a08a4030800d800a00340134001800a0064011803f00ba002c3b8876b0ee60154016802900de007c3638061002a00841df8001002e041492380bf110e063c0298c8880530084002802700161dac3b98001000a1dc402a83a900c6039c0c880168047002c02a81c1004e05641d481911b110066005876b0ee601543b88037008a0084000800501ce005c0058055005a209c34392c6802f155c0d88bdb109e3c32009c00b005a02441d880168017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33769 : (runProg 6 (evenMask 217) (s33769,get4 s33769 0) p33769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h35 h39 h76 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s33769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7150,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4368,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5357 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6410,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3619,(R Z7352 u128 128),(R Z165 u20 20)⟩,⟨(R u29 Z1062 29),(R Z4752 u20 20),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1832,(R Z5598 u100 100),Z1832,Z1832⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6608,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z353,Z3842,(R Z7638 u88 88),Z353⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R (R Z4942 u20 20) u76 76) u100 100),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),Z5990,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2916,Z6760,Z2916,Z2916⟩⟩,⟨⟨Z522,(R Z4088 u76 76),Z7806,Z522⟩,⟨Z1407,(R Z5074 u20 20),Z1407,Z1407⟩,⟨Z2260,Z6154,Z2260,Z2260⟩,⟨Z3105,(R Z6947 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7187 u128 128),(R u65 Z29 65)⟩,⟨Z923,Z4462,Z923,Z923⟩,⟨(R u93 Z1594 93),(R Z5389 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R Z6454 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3675,(R Z7394 u128 128),Z244⟩,⟨Z1111,(R Z4788 u20 20),Z1111,Z1111⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨Z2731,(R Z6650 u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z371 16),Z3875,(R Z7671 u88 88),(R u16 Z371 16)⟩,⟨Z1322,(R (R Z4969 u76 76) u100 100),Z1322,Z1322⟩,⟨Z2152,(R Z6026 u128 128),Z2152,Z2152⟩,⟨Z2978,Z6815,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z570 16),Z4134,Z7840,(R u16 Z570 16)⟩,⟨Z1440,Z5097,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6206,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,(R (R Z6981 u88 88) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,Z7250,(R u65 Z62 65)⟩,⟨Z967,Z4546,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6492 u88 88) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3729,Z7542,Z276⟩,⟨(R Z1147 u88 88),Z4827,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u120 Z2775 120),Z6684,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3978,Z7712,(R u65 Z441 65)⟩,⟨Z1350,(R Z4996 u76 76),Z1350,Z1350⟩,⟨Z2183,Z6064,Z2183,Z2183⟩,⟨(R Z3020 u60 60),Z6843,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4258 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z6252,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,Z7025,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3575,Z7285,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u39 (R u35 Z1771 35) 39),Z5501,(R u39 (R u35 Z1771 35) 39),(R u39 (R u35 Z1771 35) 39)⟩,⟨(R u49 Z2588 49),Z6542,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z3793,Z7595,Z298⟩,⟨Z1192,(R (R Z4905 u20 20) u76 76),Z1192,Z1192⟩,⟨(R (R u39 Z2001 39) u47 47),Z5935,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2822 120),Z6728,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z491,Z4046,Z7750,Z491⟩,⟨Z1376,(R (R Z5020 u76 76) u100 100),Z1376,Z1376⟩,⟨(R Z2236 u99 99),Z6106,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u124 Z3080 124),(R Z6873 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4308 u20 20),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1504 29),(R Z5325 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R Z7157 u128 128),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4384 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5366 u20 20),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2498 49),Z6424,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z179,Z3635,Z7357,Z179⟩,⟨(R u93 Z1082 93),Z4756,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z5608 u100 100),Z1836,Z1836⟩,⟨(R u124 Z2663 124),Z6618,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3849,(R Z7646 u88 88),(R u16 Z358 16)⟩,⟨(R u93 Z1281 93),(R (R Z4947 u20 20) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z6002,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R Z6767 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,(R Z4100 u76 76),Z7815,Z554⟩,⟨Z1411,(R Z5079 u20 20),Z1411,Z1411⟩,⟨Z2269,Z6170,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6953,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z7231 u88 88),(R u65 Z34 65)⟩,⟨Z927,Z4494,Z927,Z927⟩,⟨(R u16 Z1623 16),(R Z5411 u20 20),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2521 113),(R Z6466 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3688,(R Z7504 u88 88),Z256⟩,⟨Z1119,(R Z4794 u20 20),Z1119,Z1119⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R Z2755 u56 56),Z6660,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z386,Z3879,(R (R Z7677 u88 88) u128 128),Z386⟩,⟨Z1328,(R Z4978 u76 76),Z1328,Z1328⟩,⟨Z2159,Z6034,Z2159,Z2159⟩,⟨(R u124 Z2985 124),(R Z6822 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z574,Z4148,(R Z7847 u128 128),Z574⟩,⟨(R u124 Z1446 124),Z5116,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),Z6995,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z7254,(R u65 Z66 65)⟩,⟨Z971,(R Z4556 u100 100),Z971,Z971⟩,⟨(R Z1733 u33 33),Z5457,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3737,Z7546,Z284⟩,⟨Z1153,(R Z4849 u100 100),Z1153,Z1153⟩,⟨Z1971,(R Z5768 u100 100),Z1971,Z1971⟩,⟨Z2780,Z6696,Z2780,Z2780⟩⟩,⟨⟨Z460,Z3992,Z7721,Z460⟩,⟨Z1356,(R (R Z5002 u76 76) u100 100),Z1356,Z1356⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u124 Z3028 124),(R Z6847 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4266 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),(R Z5155 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6264,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3280,Z7039,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,Z7313,(R u65 Z115 65)⟩,⟨Z1030,(R Z4733 u76 76),Z1030,Z1030⟩,⟨(R u35 Z1820 35),(R Z5522 u100 100),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3799,Z7612,(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z1196 u88 88),(R Z4910 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2034 39),Z5960,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2867 120),Z6738,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z504,(R (R Z4058 u20 20) u76 76),Z7754,Z504⟩,⟨Z1383,(R Z5027 u76 76),Z1383,Z1383⟩,⟨(R Z2240 u99 99),Z6120,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 Z3087 124),(R Z6882 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4316,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1508 29),(R Z5334 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u16 Z2453 16),Z6370,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3352,Z7092,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7176 u88 88),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4414,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5373 u20 20) u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3642,Z7374,(R (R Z192 u76 76) u100 100)⟩,⟨Z1096,Z4761,Z1096,Z1096⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5632,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6626 u128 128),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R u16 Z362 16),Z3855,(R (R Z7651 u88 88) u128 128),(R u16 Z362 16)⟩,⟨(R u93 Z1293 93),(R Z4955 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6010,Z2133,Z2133⟩,⟨Z2964,Z6773,Z2964,Z2964⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4114 u76 76),Z7821,(R (R Z561 u76 76) u79 79)⟩,⟨Z1416,Z5088,Z1416,Z1416⟩,⟨(R (R Z2290 u76 76) u100 100),Z6184,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3158,Z6965,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R (R Z7237 u88 88) u128 128),(R u1 Z38 1)⟩,⟨Z932,Z4520,Z932,Z932⟩,⟨Z1628,Z5422,Z1628,Z1628⟩,⟨(R u49 Z2525 49),(R Z6474 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3708,Z7523,Z263⟩,⟨Z1138,(R Z4803 u100 100),Z1138,Z1138⟩,⟨Z1948,(R Z5712 u100 100),Z1948,Z1948⟩,⟨(R u120 Z2763 120),Z6668,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3883,Z7690,(R Z402 u88 88)⟩,⟨Z1333,(R Z4982 u76 76),Z1333,Z1333⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨Z2989,Z6831,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z578 16),Z4162,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u124 Z1454 124),Z5122,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3216,Z7011,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,Z7269,(R u65 Z70 65)⟩,⟨Z982,Z4598,Z982,Z982⟩,⟨(R Z1737 u33 33),(R Z5464 u100 100),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z288,Z3756,Z7552,Z288⟩,⟨Z1160,Z4854,Z1160,Z1160⟩,⟨Z1975,(R Z5781 u100 100),Z1975,Z1975⟩,⟨Z2802,(R Z6712 u128 128),Z2802,Z2802⟩⟩,⟨⟨Z471,Z4002,(R Z7731 u128 128),Z471⟩,⟨Z1360,(R Z5007 u76 76),Z1360,Z1360⟩,⟨(R u35 Z2198 35),Z6088,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u124 Z3032 124),(R Z6862 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4274 u20 20) u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5173,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R Z7332 u88 88),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),(R Z4738 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1824 35),Z5537,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z3813,Z7618,Z329⟩,⟨Z1203,(R Z4916 u76 76),Z1203,Z1203⟩,⟨Z2043,Z5968,Z2043,Z2043⟩,⟨(R (R u120 Z2887 120) u128 128),Z6750,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4066 u76 76),Z7761,(R Z509 u76 76)⟩,⟨Z1391,(R Z5041 u76 76),Z1391,Z1391⟩,⟨Z2244,Z6130,Z2244,Z2244⟩,⟨(R u124 Z3094 124),Z6901,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4330 u100 100),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1527 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2466,Z6382,Z2466,Z2466⟩,⟨Z3359,(R Z7106 u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7181,(R u65 Z25 65)⟩,⟨Z908,Z4426,Z908,Z908⟩,⟨(R u93 Z1581 93),(R (R Z5381 u20 20) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R Z7382 u128 128),(R u65 Z221 65)⟩,⟨Z1106,(R Z4784 u20 20),Z1106,Z1106⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6634,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3866,(R (R Z7666 u88 88) u128 128),(R u16 Z367 16)⟩,⟨Z1315,(R Z4961 u76 76),Z1315,Z1315⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨(R Z2970 u60 60),Z6798,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4126 u20 20),(R Z7829 u128 128),(R u16 Z566 16)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5092 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3179,(R Z6974 u88 88),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7242,(R u1 Z42 1)⟩,⟨(R Z958 u20 20),Z4532,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5434,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6484 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3719,(R Z7530 u128 128),Z269⟩,⟨(R Z1143 u88 88),Z4815,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u120 Z2771 120),Z6678,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z406,Z3889,(R Z7696 u128 128),Z406⟩,⟨Z1344,(R Z4991 u76 76),Z1344,Z1344⟩,⟨Z2177,(R Z6056 u88 88),Z2177,Z2177⟩,⟨Z3012,(R Z6838 u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u16 Z582 16),Z4182,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1477 29),Z5139,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6242,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3258 u128 128),Z7020,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,Z7276,(R u1 Z90 1)⟩,⟨Z988,Z4654,Z988,Z988⟩,⟨(R Z1761 u100 100),Z5474,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2577 49),(R Z6530 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,Z3763,(R (R Z7577 u88 88) u128 128),Z294⟩,⟨Z1170,(R Z4863 u100 100),Z1170,Z1170⟩,⟨(R u39 (R u35 Z1984 35) 39),Z5845,(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨(R u120 Z2815 120),Z6721,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z482,Z4016,Z7746,Z482⟩,⟨Z1368,(R (R Z5014 u76 76) u100 100),Z1368,Z1368⟩,⟨(R Z2212 u47 47),(R Z6098 u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3038,Z6866,Z3038,Z3038⟩⟩,⟨⟨Z722,(R Z4292 u20 20),Z722,Z722⟩,⟨(R u93 Z1499 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6284,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3601,(R Z7339 u88 88),Z159⟩,⟨(R Z1041 u88 88),(R Z4745 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1828 35),Z5579,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6568 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z349 u103 103),Z3818,(R Z7633 u88 88),(R Z349 u103 103)⟩,⟨(R Z1222 u20 20),(R (R Z4938 u20 20) u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u120 Z2072 120),(R Z5982 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6756,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4080 u76 76),(R Z7768 u128 128),(R u15 Z513 15)⟩,⟨Z1396,(R Z5049 u76 76),Z1396,Z1396⟩,⟨Z2251,Z6142,Z2251,Z2251⟩,⟨(R (R u124 Z3101 124) u128 128),Z6910,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u16 Z791 16),Z4350,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1531 93),(R Z5347 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6400 u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3373,Z7131,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7152,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4378,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5358 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z6412,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3620,Z7354,(R Z166 u20 20)⟩,⟨(R u93 Z1070 93),Z4753,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5601,Z1833,Z1833⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6610,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z354,Z3843,(R (R Z7642 u88 88) u128 128),Z354⟩,⟨(R u29 Z1255 29),(R (R Z4943 u20 20) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2107 u33 33),Z5992,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2921 113),Z6761,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R Z4094 u76 76),(R Z7807 u128 128),Z528⟩,⟨Z1408,(R Z5075 u20 20),Z1408,Z1408⟩,⟨(R Z2266 u60 60),Z6156,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6949,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7207,(R u65 Z30 65)⟩,⟨Z924,(R Z4474 u100 100),Z924,Z924⟩,⟨(R Z1604 u79 79),(R Z5398 u20 20),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2516 113),(R Z6456 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3677,Z7395,Z247⟩,⟨Z1113,(R (R Z4789 u20 20) u100 100),Z1113,Z1113⟩,⟨Z1936,Z5688,Z1936,Z1936⟩,⟨Z2734,(R Z6652 u128 128),Z2734,Z2734⟩⟩,⟨⟨Z372,Z3876,(R (R Z7672 u88 88) u128 128),Z372⟩,⟨Z1323,(R Z4973 u76 76),Z1323,Z1323⟩,⟨Z2154,(R Z6028 u128 128),Z2154,Z2154⟩,⟨Z2979,(R Z6818 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z571 16),Z4136,(R Z7842 u128 128),(R u16 Z571 16)⟩,⟨Z1441,Z5100,Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z6210,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,Z6986,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7251,(R u65 Z63 65)⟩,⟨Z968,Z4548,Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6494,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3732,Z7543,Z277⟩,⟨Z1148,Z4831,Z1148,Z1148⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R u120 Z2776 120),(R Z6688 u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3980,Z7716,(R u65 Z447 65)⟩,⟨Z1353,(R Z4997 u76 76),Z1353,Z1353⟩,⟨Z2184,Z6070,Z2184,Z2184⟩,⟨(R Z3021 u60 60),Z6844,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4260 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5148 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6254,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3267,(R Z7026 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R Z7291 u128 128),(R u1 Z102 1)⟩,⟨Z1024,Z4706,Z1024,Z1024⟩,⟨(R u39 (R u35 Z1772 35) 39),Z5502,(R u39 (R u35 Z1772 35) 39),(R u39 (R u35 Z1772 35) 39)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6544,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z299,Z3794,(R Z7596 u128 128),Z299⟩,⟨Z1193,(R Z4906 u76 76),Z1193,Z1193⟩,⟨Z2030,Z5939,Z2030,Z2030⟩,⟨Z2828,Z6729,Z2828,Z2828⟩⟩,⟨⟨Z492,Z4048,Z7751,Z492⟩,⟨Z1377,(R Z5022 u76 76),Z1377,Z1377⟩,⟨(R Z2237 u99 99),Z6108,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u124 Z3081 124),Z6876,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4310 u20 20),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1505 29),(R Z5328 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6354 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3455,Z7158,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4386,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5368 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),Z6426,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3637,Z7360,(R (R Z189 u76 76) u100 100)⟩,⟨(R u93 Z1083 93),Z4757,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z5610 u100 100),Z1837,Z1837⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6620,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z359,Z3850,(R Z7647 u88 88),Z359⟩,⟨(R u93 Z1286 93),(R (R Z4950 u20 20) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z6004,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6768,Z2942,Z2942⟩⟩,⟨⟨Z558,(R Z4101 u76 76),(R Z7816 u128 128),Z558⟩,⟨Z1412,(R Z5081 u20 20),Z1412,Z1412⟩,⟨(R u124 Z2271 124),Z6172,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6959 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z7232 u88 88),Z35⟩,⟨Z929,Z4510,Z929,Z929⟩,⟨Z1624,(R Z5417 u20 20),Z1624,Z1624⟩,⟨Z2522,(R Z6468 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z257,Z3691,(R Z7505 u88 88),Z257⟩,⟨Z1127,(R Z4798 u20 20),Z1127,Z1127⟩,⟨Z1945,(R Z5708 u100 100),Z1945,Z1945⟩,⟨(R Z2756 u56 56),Z6662,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z392,Z3880,(R Z7680 u88 88),Z392⟩,⟨Z1329,(R Z4979 u76 76),Z1329,Z1329⟩,⟨Z2161,Z6036,Z2161,Z2161⟩,⟨(R u124 Z2986 124),(R Z6823 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z575,(R Z4150 u100 100),(R Z7848 u128 128),Z575⟩,⟨(R u124 Z1448 124),(R Z5117 u100 100),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2322 109),Z6220,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),Z6996,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7255,(R u65 Z67 65)⟩,⟨Z972,(R Z4562 u100 100),Z972,Z972⟩,⟨(R Z1734 u33 33),Z5458,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3738,Z7547,Z285⟩,⟨Z1154,Z4850,Z1154,Z1154⟩,⟨Z1972,(R Z5774 u100 100),Z1972,Z1972⟩,⟨Z2785,(R Z6700 u128 128),Z2785,Z2785⟩⟩,⟨⟨Z462,Z3994,Z7725,Z462⟩,⟨Z1357,(R Z5003 u76 76),Z1357,Z1357⟩,⟨Z2188,Z6080,Z2188,Z2188⟩,⟨(R u124 Z3029 124),Z6856,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z688,(R Z4268 u20 20),Z688,Z688⟩,⟨(R u93 Z1491 93),Z5158,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6266,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7054,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3586,(R Z7320 u88 88),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z4735 u20 20) u76 76),Z1031,Z1031⟩,⟨(R u35 Z1821 35),Z5526,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2603 113),Z6552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3800,Z7614,(R u39 Z310 39)⟩,⟨(R Z1197 u88 88),(R (R Z4911 u76 76) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2035 39),Z5962,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2869 120),Z6741,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4060 u20 20) u76 76),Z7757,(R Z506 u76 76)⟩,⟨Z1384,(R Z5028 u76 76),Z1384,Z1384⟩,⟨(R Z2241 u99 99),(R Z6122 u88 88),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3088 124),Z6891,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4318,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1509 29),(R Z5335 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2454 16),Z6371,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3353,Z7093,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7177,(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4416,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3644,Z7375,(R (R Z193 u76 76) u100 100)⟩,⟨Z1099,Z4763,Z1099,Z1099⟩,⟨(R u45 Z1880 45),Z5633,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R Z6628 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z3856,(R Z7661 u88 88),Z363⟩,⟨(R u93 Z1299 93),(R (R Z4956 u76 76) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6012,Z2136,Z2136⟩,⟨Z2965,Z6775,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),(R Z4116 u76 76),(R Z7822 u128 128),(R Z562 u76 76)⟩,⟨Z1419,Z5089,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z6186 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3169,Z6966,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7238,(R u1 Z39 1)⟩,⟨Z933,Z4526,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),Z5426,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6478 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z266,Z3710,Z7524,Z266⟩,⟨Z1139,Z4804,Z1139,Z1139⟩,⟨Z1949,(R Z5715 u100 100),Z1949,Z1949⟩,⟨(R u120 Z2764 120),(R Z6672 u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3884,Z7691,(R (R Z403 u80 80) u88 88)⟩,⟨Z1335,(R Z4985 u76 76),Z1335,Z1335⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨Z2990,Z6832,Z2990,Z2990⟩⟩,⟨⟨Z579,Z4166,Z579,Z579⟩,⟨(R u124 Z1457 124),(R Z5128 u100 100),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),(R Z6232 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u47 47),Z7014,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z7270,(R u65 Z71 65)⟩,⟨Z984,Z4602,Z984,Z984⟩,⟨Z1756,(R Z5466 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3758,Z7555,Z289⟩,⟨Z1165,Z4857,Z1165,Z1165⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨Z2805,Z6714,Z2805,Z2805⟩⟩,⟨⟨Z472,Z4006,Z7741,Z472⟩,⟨Z1362,(R Z5010 u76 76),Z1362,Z1362⟩,⟨(R u35 Z2204 35),Z6090,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u124 Z3033 124),Z6863,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4276 u20 20) u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5313 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z7064,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R Z7333 u88 88),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),(R Z4740 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1825 35),Z5541,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2616 113),Z6562,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z3814,Z7621,Z332⟩,⟨Z1204,(R Z4919 u76 76),Z1204,Z1204⟩,⟨(R Z2056 u56 56),Z5974,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6752 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z510,(R Z4070 u76 76),(R Z7762 u128 128),Z510⟩,⟨Z1392,(R Z5042 u76 76),Z1392,Z1392⟩,⟨Z2246,Z6131,Z2246,Z2246⟩,⟨(R u124 Z3098 124),(R Z6905 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4332 u100 100),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1528 93),(R Z5343 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2472,Z6386,Z2472,Z2472⟩,⟨Z3366,(R Z7111 u88 88),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7182,(R u65 Z26 65)⟩,⟨Z920,(R Z4430 u100 100),Z920,Z920⟩,⟨(R u93 Z1583 93),(R Z5383 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R Z6448 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,Z7383,(R u65 Z226 65)⟩,⟨Z1107,(R Z4785 u20 20),Z1107,Z1107⟩,⟨(R u109 Z1906 109),(R Z5666 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6636,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3868,(R Z7667 u88 88),(R u16 Z368 16)⟩,⟨Z1316,(R Z4965 u76 76),Z1316,Z1316⟩,⟨Z2147,Z6020,Z2147,Z2147⟩,⟨(R u124 Z2973 124),Z6799,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z567,(R Z4128 u20 20),(R Z7831 u128 128),Z567⟩,⟨(R (R Z1437 u20 20) u60 60),Z5093,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3180,(R Z6975 u88 88),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,Z7243,(R u1 Z43 1)⟩,⟨(R Z959 u20 20),Z4533,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5436,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6486 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3722,Z7539,Z270⟩,⟨(R Z1144 u88 88),(R Z4816 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,Z5723,Z1960,Z1960⟩,⟨(R u120 Z2772 120),Z6680,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3892,Z7706,(R u1 Z408 1)⟩,⟨Z1347,(R (R Z4992 u76 76) u100 100),Z1347,Z1347⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨Z3015,Z6840,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z583 16),Z4186,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5141,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2331 45),Z6244,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3259 u128 128),(R Z7021 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R Z7277 u128 128),(R u1 Z91 1)⟩,⟨Z1017,Z4656,Z1017,Z1017⟩,⟨(R Z1762 u100 100),Z5476,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6532 u128 128),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z295,Z3765,(R Z7587 u128 128),Z295⟩,⟨Z1172,(R Z4866 u100 100),Z1172,Z1172⟩,⟨(R u39 Z1987 39),Z5846,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2817 120),Z6724,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z483,Z4024,(R Z7747 u128 128),Z483⟩,⟨Z1369,(R (R Z5015 u76 76) u100 100),Z1369,Z1369⟩,⟨Z2219,(R Z6100 u128 128),Z2219,Z2219⟩,⟨Z3043,Z6867,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4294 u20 20),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1500,(R Z5318 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6288,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3326,(R Z7083 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3613,(R (R Z7342 u88 88) u128 128),(R Z162 u20 20)⟩,⟨Z1042,(R Z4746 u76 76),Z1042,Z1042⟩,⟨Z1829,Z5580,Z1829,Z1829⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6602,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3823,(R Z7635 u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4939 u20 20) u76 76),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),(R Z5984 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6757,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4082 u76 76) u100 100),Z7797,(R u15 Z517 15)⟩,⟨Z1400,(R Z5050 u76 76),Z1400,Z1400⟩,⟨Z2253,Z6146,Z2253,Z2253⟩,⟨(R u124 Z3102 124),Z6911,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4352,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1532 93),(R Z5352 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6402 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3375,Z7132,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7154,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4380,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R (R Z5363 u20 20) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6418,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3632,Z7355,(R Z167 u20 20)⟩,⟨(R u93 Z1076 93),Z4754,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6614,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u16 Z355 16),Z3847,(R Z7644 u88 88),(R u16 Z355 16)⟩,⟨(R u29 Z1261 29),(R (R Z4945 u20 20) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z5998,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z6762,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4096 u76 76),Z7810,(R u15 Z531 15)⟩,⟨Z1409,(R Z5077 u20 20),Z1409,Z1409⟩,⟨(R Z2267 u60 60),Z6164,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6951,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7227 u88 88),(R u65 Z31 65)⟩,⟨Z925,(R Z4476 u100 100),Z925,Z925⟩,⟨Z1606,(R Z5403 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z6462 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z249,Z3682,Z7493,Z249⟩,⟨Z1114,(R Z4790 u20 20),Z1114,Z1114⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨Z2742,Z6654,Z2742,Z2742⟩⟩,⟨⟨Z380,Z3877,(R Z7673 u88 88),Z380⟩,⟨Z1326,(R Z4974 u76 76),Z1326,Z1326⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨(R u124 Z2983 124),(R Z6819 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4138,Z7844,(R u16 Z572 16)⟩,⟨(R u124 Z1443 124),Z5101,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),Z6212,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),(R Z6991 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,Z7252,(R u65 Z64 65)⟩,⟨Z969,Z4552,Z969,Z969⟩,⟨Z1712,(R Z5454 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6496,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3733,Z7544,Z281⟩,⟨Z1149,Z4838,Z1149,Z1149⟩,⟨Z1967,Z5745,Z1967,Z1967⟩,⟨Z2777,Z6690,Z2777,Z2777⟩⟩,⟨⟨Z455,(R Z3986 u20 20),(R Z7717 u128 128),Z455⟩,⟨Z1354,(R Z5000 u76 76),Z1354,Z1354⟩,⟨Z2185,Z6074,Z2185,Z2185⟩,⟨(R Z3023 u60 60),Z6845,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4261 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5150 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3268,Z7029,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3581,Z7310,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1025,Z4708,Z1025,Z1025⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5510,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 Z2590 49),Z6546,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3795,Z7610,Z300⟩,⟨Z1194,(R Z4908 u76 76),Z1194,Z1194⟩,⟨(R u39 Z2031 39),Z5954,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2831,(R Z6730 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z502,(R Z4050 u76 76),Z7752,Z502⟩,⟨Z1380,(R Z5023 u76 76),Z1380,Z1380⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u124 Z3082 124),(R Z6877 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4312 u20 20),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1506 29),(R Z5329 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7161,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4388,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5371 u20 20),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6428,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3639,(R Z7361 u128 128),(R Z190 u100 100)⟩,⟨Z1091,(R Z4758 u100 100),Z1091,Z1091⟩,⟨Z1838,(R Z5611 u100 100),Z1838,Z1838⟩,⟨(R u120 Z2667 120),Z6622,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z360,Z3852,(R Z7649 u88 88),Z360⟩,⟨(R u93 Z1287 93),(R (R Z4951 u20 20) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6769,Z2946,Z2946⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4102 u76 76),Z7818,(R (R Z559 u76 76) u79 79)⟩,⟨Z1413,(R Z5082 u20 20),Z1413,Z1413⟩,⟨(R u124 Z2274 124),Z6178,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6961,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7234 u88 88),(R u1 Z36 1)⟩,⟨Z930,(R Z4514 u100 100),Z930,Z930⟩,⟨(R u16 Z1625 16),Z5420,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2523 49),(R Z6470 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3706,Z7514,Z261⟩,⟨Z1128,Z4799,Z1128,Z1128⟩,⟨Z1946,(R Z5710 u100 100),Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6664,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3881,(R (R Z7681 u88 88) u128 128),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,(R Z4980 u76 76),Z1330,Z1330⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨(R u124 Z2987 124),(R (R Z6828 u88 88) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4152 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1450,Z5118,Z1450,Z1450⟩,⟨(R u109 Z2323 109),Z6222,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z6999,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7256 u128 128),(R u65 Z68 65)⟩,⟨Z979,(R Z4584 u100 100),Z979,Z979⟩,⟨(R Z1735 u33 33),Z5459,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3739,Z7550,Z286⟩,⟨Z1155,Z4852,Z1155,Z1155⟩,⟨Z1973,(R Z5777 u100 100),Z1973,Z1973⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨Z466,Z3996,(R Z7726 u128 128),Z466⟩,⟨Z1358,(R Z5005 u76 76),Z1358,Z1358⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u124 Z3030 124),Z6857,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4270 u20 20),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1492 93),Z5160,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6268,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3290 u56 56) u60 60),Z7055,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7328,(R u65 Z117 65)⟩,⟨Z1035,(R Z4736 u76 76),Z1035,Z1035⟩,⟨(R u35 Z1822 35),Z5527,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3809,Z7616,(R u39 (R u15 Z318 15) 39)⟩,⟨(R Z1198 u88 88),(R Z4912 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2037 39),Z5964,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2872 120),Z6742,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4062 u76 76),(R Z7758 u128 128),(R Z507 u76 76)⟩,⟨Z1385,(R Z5036 u76 76),Z1385,Z1385⟩,⟨Z2242,(R Z6124 u88 88),Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z6894,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4322,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1510 29),(R Z5340 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2455 16),Z6372,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3355,(R Z7094 u128 128),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7178,(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4418,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5376 u20 20) u100 100),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R Z7376 u128 128),(R u1 Z195 1)⟩,⟨Z1101,Z4766,Z1101,Z1101⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5646,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2705,Z6630,Z2705,Z2705⟩⟩,⟨⟨(R u16 Z364 16),Z3857,(R Z7662 u88 88),(R u16 Z364 16)⟩,⟨Z1304,(R Z4957 u76 76),Z1304,Z1304⟩,⟨Z2138,Z6014,Z2138,Z2138⟩,⟨(R Z2967 u60 60),Z6777,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4118 u76 76),Z7825,(R (R Z563 u76 76) u79 79)⟩,⟨Z1425,Z5090,Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R Z6188 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3171,(R Z6971 u88 88),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7240,(R u1 Z40 1)⟩,⟨Z934,Z4528,Z934,Z934⟩,⟨(R (R Z1654 u88 88) u128 128),Z5432,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2527 49),(R Z6480 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3712,Z7526,Z267⟩,⟨Z1140,Z4811,Z1140,Z1140⟩,⟨Z1950,(R Z5716 u100 100),Z1950,Z1950⟩,⟨Z2768,Z6674,Z2768,Z2768⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3885,Z7692,(R (R Z404 u80 80) u88 88)⟩,⟨Z1341,(R Z4986 u76 76),Z1341,Z1341⟩,⟨Z2175,Z6052,Z2175,Z2175⟩,⟨Z2997,Z6833,Z2997,Z2997⟩⟩,⟨⟨Z580,Z4170,Z580,Z580⟩,⟨(R Z1460 u76 76),Z5132,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u47 47),Z7016,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7271 u128 128),Z88⟩,⟨Z985,Z4650,Z985,Z985⟩,⟨(R Z1759 u100 100),(R Z5467 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2575,Z6524,Z2575,Z2575⟩⟩,⟨⟨Z290,Z3759,Z7559,Z290⟩,⟨Z1167,(R Z4859 u100 100),Z1167,Z1167⟩,⟨(R u39 (R u35 Z1978 35) 39),Z5810,(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨(R u39 Z2807 39),Z6717,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z475,Z4008,Z7742,Z475⟩,⟨Z1364,(R Z5011 u76 76),Z1364,Z1364⟩,⟨Z2205,Z6094,Z2205,Z2205⟩,⟨(R u124 Z3034 124),Z6864,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4286 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5314 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6278,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z7066,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3595,(R Z7335 u88 88),(R Z139 u99 99)⟩,⟨Z1039,(R (R Z4741 u76 76) u100 100),Z1039,Z1039⟩,⟨(R u35 Z1826 35),Z5554,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R Z2626 u99 99),Z6564,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z347 u79 79),Z3816,Z7625,(R Z347 u79 79)⟩,⟨Z1209,(R Z4920 u76 76),Z1209,Z1209⟩,⟨(R u120 Z2070 120),Z5978,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6753,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4074 u76 76),(R Z7765 u128 128),(R Z511 u76 76)⟩,⟨Z1394,(R Z5045 u76 76),Z1394,Z1394⟩,⟨Z2247,Z6132,Z2247,Z2247⟩,⟨(R (R u124 Z3099 124) u128 128),Z6906,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u16 Z789 16),Z4334,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1529 93),(R Z5345 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u128 128),Z6390,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3368,(R Z7127 u128 128),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3470,Z7184,(R u65 Z27 65)⟩,⟨Z921,(R Z4432 u100 100),Z921,Z921⟩,⟨(R u93 Z1590 93),(R Z5384 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6450 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7386,(R u65 Z227 65)⟩,⟨Z1108,(R Z4786 u20 20),Z1108,Z1108⟩,⟨(R Z1920 u103 103),Z5674,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6640,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z369,Z3873,(R Z7668 u88 88),Z369⟩,⟨Z1319,(R Z4966 u76 76),Z1319,Z1319⟩,⟨Z2150,Z6022,Z2150,Z2150⟩,⟨(R u124 Z2975 124),Z6804,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z568,Z4130,Z7835,Z568⟩,⟨(R (R Z1438 u20 20) u60 60),Z5095,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z6202,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3181,(R Z6976 u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R Z7247 u128 128),(R u1 Z44 1)⟩,⟨(R Z960 u20 20),Z4534,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5441,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6488 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z273,Z3724,Z7540,Z273⟩,⟨(R Z1145 u88 88),Z4817,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u120 Z2773 120),Z6682,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u76 76),Z7710,(R u65 Z434 65)⟩,⟨Z1348,(R Z4993 u76 76),Z1348,Z1348⟩,⟨Z2180,Z6060,Z2180,Z2180⟩,⟨Z3017,Z6841,Z3017,Z3017⟩⟩,⟨⟨(R u16 Z584 16),(R Z4254 u20 20),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1484 93),Z5142,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z6246 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3260 u128 128),Z7022,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3572,Z7281,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1018,Z4668,Z1018,Z1018⟩,⟨Z1763,Z5479,Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6538,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z296,Z3767,Z7590,Z296⟩,⟨Z1174,(R Z4867 u100 100),Z1174,Z1174⟩,⟨(R u39 (R u35 Z1989 35) 39),Z5868,(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,⟨(R u120 Z2818 120),Z6725,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z484,Z4028,Z7748,Z484⟩,⟨Z1370,(R (R Z5016 u76 76) u100 100),Z1370,Z1370⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨Z3044,(R Z6868 u128 128),Z3044,Z3044⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4296 u20 20),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1501 29),(R Z5321 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z6291 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z163,Z3614,Z7343,Z163⟩,⟨(R u29 Z1044 29),(R Z4749 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5592,Z1830,Z1830⟩,⟨(R (R Z2651 u20 20) u56 56),Z6604,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3830,(R Z7636 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4940 u20 20) u76 76),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5986,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2893,Z6758,Z2893,Z2893⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4084 u76 76) u100 100),Z7801,(R u15 Z518 15)⟩,⟨Z1403,(R Z5056 u76 76),Z1403,Z1403⟩,⟨Z2255,Z6148,Z2255,Z2255⟩,⟨(R (R u124 Z3103 124) u128 128),Z6926,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u16 Z795 16),Z4364,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1533 93),(R (R Z5353 u20 20) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6404 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3376,Z7135,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,Z7156,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4382 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5364 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z6420,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z173,Z3633,Z7356,Z173⟩,⟨(R u93 Z1077 93),Z4755,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5603,Z1835,Z1835⟩,⟨(R u120 Z2661 120),Z6616,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z356,Z3848,(R Z7645 u88 88),Z356⟩,⟨(R u29 Z1267 29),(R (R Z4946 u20 20) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z6000,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R Z6763 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,(R Z4098 u76 76),(R Z7811 u128 128),Z536⟩,⟨Z1410,(R (R Z5078 u20 20) u100 100),Z1410,Z1410⟩,⟨(R Z2268 u60 60),(R Z6168 u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6952,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7230 u88 88),(R u65 Z32 65)⟩,⟨Z926,Z4478,Z926,Z926⟩,⟨Z1621,(R Z5410 u20 20),Z1621,Z1621⟩,⟨(R u113 Z2519 113),(R Z6464 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3684,(R Z7500 u128 128),Z255⟩,⟨Z1117,(R Z4793 u20 20),Z1117,Z1117⟩,⟨Z1940,Z5696,Z1940,Z1940⟩,⟨Z2754,Z6658,Z2754,Z2754⟩⟩,⟨⟨Z383,Z3878,(R Z7676 u88 88),Z383⟩,⟨Z1327,(R Z4977 u76 76),Z1327,Z1327⟩,⟨Z2158,Z6032,Z2158,Z2158⟩,⟨(R u124 Z2984 124),(R Z6821 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z573,Z4142,Z7846,Z573⟩,⟨Z1444,Z5104,Z1444,Z1444⟩,⟨(R u109 Z2320 109),Z6214,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u128 128),Z6994,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,Z7253,(R u65 Z65 65)⟩,⟨Z970,(R Z4553 u100 100),Z970,Z970⟩,⟨Z1723,Z5455,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6502,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z3735,(R Z7545 u128 128),Z282⟩,⟨Z1152,(R Z4839 u100 100),Z1152,Z1152⟩,⟨Z1969,Z5746,Z1969,Z1969⟩,⟨Z2778,Z6692,Z2778,Z2778⟩⟩,⟨⟨Z459,Z3990,Z7718,Z459⟩,⟨Z1355,(R Z5001 u76 76),Z1355,Z1355⟩,⟨Z2186,Z6076,Z2186,Z2186⟩,⟨(R u124 Z3026 124),Z6846,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z671,(R Z4262 u20 20),Z671,Z671⟩,⟨(R u93 Z1489 93),(R Z5152 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6262,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3274,Z7037,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3582,Z7312,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1029,Z4730,Z1029,Z1029⟩,⟨(R u35 Z1819 35),Z5516,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6548,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3797,(R Z7611 u128 128),(R u15 Z308 15)⟩,⟨(R Z1195 u88 88),(R Z4909 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2032 39),Z5958,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2839 u103 103),Z6734,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z503,(R Z4052 u76 76),(R Z7753 u128 128),Z503⟩,⟨Z1381,(R Z5024 u76 76),Z1381,Z1381⟩,⟨(R Z2239 u99 99),Z6118,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u124 Z3086 124),(R Z6880 u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4314,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1507 29),(R (R Z5330 u20 20) u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2452,Z6362,Z2452,Z2452⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7165,(R u65 Z20 65)⟩,⟨Z883,Z4402,Z883,Z883⟩,⟨(R u29 Z1566 29),(R Z5372 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3641,Z7371,(R (R Z191 u76 76) u100 100)⟩,⟨Z1095,Z4759,Z1095,Z1095⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨(R u124 Z2669 124),Z6624,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3854,(R Z7650 u88 88),(R u16 Z361 16)⟩,⟨(R u93 Z1292 93),(R Z4954 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2953,Z6771,Z2953,Z2953⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4104 u76 76),Z7819,(R (R Z560 u76 76) u79 79)⟩,⟨Z1414,(R Z5083 u20 20),Z1414,Z1414⟩,⟨(R u124 Z2280 124),Z6182,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6964,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7236 u88 88),(R u1 Z37 1)⟩,⟨Z931,(R Z4516 u100 100),Z931,Z931⟩,⟨(R u16 Z1626 16),(R Z5421 u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2524 49),(R Z6472 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3707,(R Z7521 u128 128),Z262⟩,⟨Z1131,Z4802,Z1131,Z1131⟩,⟨Z1947,(R Z5711 u100 100),Z1947,Z1947⟩,⟨(R u120 Z2762 120),Z6666,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3882,Z7689,(R Z401 u80 80)⟩,⟨Z1332,(R (R Z4981 u76 76) u100 100),Z1332,Z1332⟩,⟨Z2164,Z6040,Z2164,Z2164⟩,⟨(R u124 Z2988 124),Z6829,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4156,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1452 124),Z5121,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z7000 u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,Z7266,(R u65 Z69 65)⟩,⟨Z980,(R Z4588 u100 100),Z980,Z980⟩,⟨(R Z1736 u33 33),Z5462,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2556 113),Z6514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z3741,(R Z7551 u128 128),Z287⟩,⟨Z1158,Z4853,Z1158,Z1158⟩,⟨Z1974,(R Z5778 u100 100),Z1974,Z1974⟩,⟨(R u39 Z2801 39),(R Z6708 u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z469,Z3998,(R Z7729 u128 128),Z469⟩,⟨Z1359,(R Z5006 u76 76),Z1359,Z1359⟩,⟨(R u35 Z2197 35),Z6086,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u124 Z3031 124),Z6861,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z715,(R Z4272 u20 20),Z715,Z715⟩,⟨(R u93 Z1493 93),Z5172,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6270,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,(R Z7056 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R Z7331 u128 128),(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),(R Z4737 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1823 35),(R Z5532 u100 100),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3811,(R Z7617 u128 128),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z1199 u88 88),(R Z4915 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨(R u120 Z2878 120),Z6748,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4064 u76 76),Z7759,(R Z508 u76 76)⟩,⟨Z1388,(R Z5037 u76 76),Z1388,Z1388⟩,⟨Z2243,Z6128,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z6895,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4328,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1526,(R Z5341 u20 20),Z1526,Z1526⟩,⟨(R Z2456 u47 47),Z6378,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3357,Z7100,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7180,(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4422,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3649,Z7381,(R Z218 u13 13)⟩,⟨Z1102,Z4767,Z1102,Z1102⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5657,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2708 113),Z6632,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3861,(R Z7665 u88 88),Z365⟩,⟨Z1307,(R Z4960 u76 76),Z1307,Z1307⟩,⟨Z2144,Z6016,Z2144,Z2144⟩,⟨(R Z2968 u60 60),Z6796,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4120 u76 76),(R Z7826 u128 128),(R Z564 u79 79)⟩,⟨(R Z1434 u20 20),Z5091,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6192,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3173,(R Z6972 u88 88),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z7241,(R u1 Z41 1)⟩,⟨Z936,Z4530,Z936,Z936⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5433 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),(R Z6482 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z268,Z3713,Z7529,Z268⟩,⟨(R Z1142 u88 88),Z4812,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨Z2769,Z6676,Z2769,Z2769⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3886,Z7695,(R (R Z405 u80 80) u88 88)⟩,⟨Z1343,(R Z4990 u76 76),Z1343,Z1343⟩,⟨Z2176,(R Z6054 u88 88),Z2176,Z2176⟩,⟨Z2999,Z6834,Z2999,Z2999⟩⟩,⟨⟨Z581,Z4172,Z581,Z581⟩,⟨(R u29 Z1473 29),(R Z5138 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6240,Z2329,Z2329⟩,⟨(R Z3237 u47 47),Z7017,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z7272,(R u1 Z89 1)⟩,⟨Z986,Z4652,Z986,Z986⟩,⟨(R Z1760 u100 100),(R Z5468 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2576 49),Z6528,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z3762,(R Z7571 u88 88),Z293⟩,⟨Z1169,(R Z4862 u100 100),Z1169,Z1169⟩,⟨(R u39 (R u35 Z1983 35) 39),Z5838,(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨(R Z2809 u56 56),(R Z6719 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z478,(R Z4010 u100 100),Z7743,Z478⟩,⟨Z1367,(R (R Z5012 u76 76) u100 100),Z1367,Z1367⟩,⟨(R u35 Z2209 35),Z6096,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u124 Z3035 124),Z6865,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4288 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5316 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6280,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,(R Z7067 u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7337 u88 88),Z141⟩,⟨(R Z1040 u88 88),(R Z4744 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1827 35),Z5567,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2628,(R Z6566 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3817,(R Z7629 u128 128),(R (R Z348 u79 79) u103 103)⟩,⟨Z1215,(R (R Z4937 u20 20) u76 76),Z1215,Z1215⟩,⟨Z2071,Z5980,Z2071,Z2071⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6754,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z512,(R Z4078 u76 76),(R Z7767 u128 128),Z512⟩,⟨Z1395,(R Z5046 u76 76),Z1395,Z1395⟩,⟨Z2249,Z6138,Z2249,Z2249⟩,⟨(R (R u124 Z3100 124) u128 128),Z6907,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 Z790 16),Z4336,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1530 93),(R Z5346 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2483 u80 80),(R Z6398 u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3372,Z7130,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,Z7185,(R u65 Z28 65)⟩,⟨Z922,Z4450,Z922,Z922⟩,⟨(R u93 Z1592 93),(R Z5385 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R Z6452 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,Z7390,(R u65 Z233 65)⟩,⟨Z1109,(R Z4787 u20 20),Z1109,Z1109⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6648,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3874,(R Z7669 u88 88),(R u16 Z370 16)⟩,⟨Z1321,(R Z4968 u76 76),Z1321,Z1321⟩,⟨Z2151,Z6024,Z2151,Z2151⟩,⟨(R u124 Z2976 124),(R Z6805 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z569,Z4132,(R Z7836 u128 128),Z569⟩,⟨(R (R Z1439 u20 20) u60 60),Z5096,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6204,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3182,(R Z6977 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7249,(R u1 Z45 1)⟩,⟨Z962,Z4536,Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6490 u88 88) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z3725,Z7541,Z275⟩,⟨Z1146,Z4820,Z1146,Z1146⟩,⟨Z1962,Z5733,Z1962,Z1962⟩,⟨(R u120 Z2774 120),Z6683,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u76 76),(R Z7711 u128 128),(R u65 Z440 65)⟩,⟨Z1349,(R Z4995 u76 76),Z1349,Z1349⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨Z3018,Z6842,Z3018,Z3018⟩⟩,⟨⟨Z585,(R Z4256 u20 20),Z585,Z585⟩,⟨(R u93 Z1485 93),Z5143,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z6248 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3261 u128 128),Z7024,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R Z7282 u128 128),(R u1 Z100 1)⟩,⟨Z1019,Z4676,Z1019,Z1019⟩,⟨(R u39 (R u35 Z1770 35) 39),Z5480,(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6540,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z297,Z3774,Z7592,Z297⟩,⟨Z1187,Z4875,Z1187,Z1187⟩,⟨(R u39 (R u35 Z1996 35) 39),Z5875,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨(R u120 Z2820 120),Z6726,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z485,Z4044,Z7749,Z485⟩,⟨Z1374,(R (R Z5019 u76 76) u100 100),Z1374,Z1374⟩,⟨Z2225,Z6104,Z2225,Z2225⟩,⟨Z3051,Z6872,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4306 u20 20),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1502 29),(R Z5322 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),(R Z6292 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,Z7085,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3615,Z7345,(R Z164 u20 20)⟩,⟨(R u29 Z1051 29),(R Z4750 u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R (R Z2652 u20 20) u60 60),Z6606,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3839,(R Z7637 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4941 u20 20) u76 76),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6759,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4086 u76 76),(R Z7802 u128 128),(R u15 Z519 15)⟩,⟨Z1406,(R Z5073 u20 20),Z1406,Z1406⟩,⟨Z2257,Z6150,Z2257,Z2257⟩,⟨(R (R u124 Z3104 124) u128 128),Z6946,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u16 Z803 16),Z4366,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1534 93),(R Z5354 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6408,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33769 ok33769)
