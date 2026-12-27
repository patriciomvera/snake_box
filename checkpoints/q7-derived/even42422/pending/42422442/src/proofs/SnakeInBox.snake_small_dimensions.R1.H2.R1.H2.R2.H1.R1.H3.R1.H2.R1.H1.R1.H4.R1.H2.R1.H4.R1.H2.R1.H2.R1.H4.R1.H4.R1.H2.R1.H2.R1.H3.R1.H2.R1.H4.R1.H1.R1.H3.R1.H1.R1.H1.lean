import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s36889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 82470351863830) (lf 57349)) (node (lf 57728185999369) (lf 116561118134336) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 1135012667535769664) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 1130533262801600592) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1122313) (lf 13087522846) (lf 882796790993584166) (lf 1122313)) (node (lf 16308953267) (lf 1116992773749653534) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 936833943771676680) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641205973) (lf 882780299661443080) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 963877533915988008) (lf 1107993268392230980) (lf 14295408787)) (node (lf 2056383) (lf 7822338313941447966760) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130533258372415502) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 140746884317196) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1466531) (lf 139648580960286) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 7379562416274619760686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1153056754067488782) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1062931982679998486) (lf 1204363)) (node (lf 8633859947400709554314) (lf 117661435084876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 9371900862525073948744) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 138004547862632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 1062940778773020710) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 9372080983420424912926) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106587207) (lf 698139315498287116) (lf 48934106587207) (lf 48934106587207)) (node (lf 65428660084791) (lf 5534662810227242549260) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12282159251) (lf 107214061289518) (lf 108858631192646) (lf 12282159251)) (node (lf 16980123837) (lf 1144050656069271592) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232471756) (lf 1062934734143586324) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445881521099734106334) (lf 7674521152677973508110) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692565637) (lf 98967589650476) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 136351119425582) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 138001863180344) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 9002758786880050085908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 891802890870915108) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 16644751446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1144031961552699470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936173) (lf 140754334695542) (lf 17248936173) (lf 17248936173))) (node (node (lf 5301854223) (lf 2031651) (lf 108858631045176) (lf 5301854223)) (node (lf 135801968418967) (lf 8264925063722461151272) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 137998105247756) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 7305649320498383061004) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1237141) (lf 963880284506996808) (lf 1098992666073038928) (lf 1237141)) (node (lf 12953575599) (lf 1116992774689177644) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1062934734277804054) (lf 14967038111) (lf 14967038111)) (node (lf 141304224751841) (lf 747675610448707598) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 127005338443943) (lf 112161863598126) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 1116998272784269364) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 936856485035114564) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 936830092259754004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 936838888352776228) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 756691604051656734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 698136016694919176) (lf 15101206733) (lf 15101206733)) (node (lf 16309182643) (lf 7674521149379438624776) (lf 16309182643) (lf 16309182643))) (node (node (lf 106505) (lf 963877533244899358) (lf 7674737355146901635140) (lf 106505)) (node (lf 1405158271937331240) (lf 1116992774420742184) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778333) (lf 738668412469018638) (lf 778333) (lf 778333)) (node (lf 140754200477940) (lf 882782499758440460) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12819095695) (lf 1135030264486920288) (lf 1108019656671527000) (lf 12819095695)) (node (lf 680003) (lf 8265105209906579554348) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 1130517866685792292) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 7674737325460087685134) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 16644472884) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 7822338321638029361206) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 108862053744710) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211591) (lf 7231862349700968775702) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 882787996242837526) (lf 548871)) (node (lf 92919873962120) (lf 138551351017536) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 1117010368217661504) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130538760359821392) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520453) (lf 11544059948) (lf 1098969576328593446) (lf 11342520453)) (node (lf 64325255864371) (lf 1117002669354450974) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 85221278810120) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 891787498916200456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670933) (lf 783720904101576748) (lf 1098986069003403332) (lf 14295670933)) (node (lf 1400987) (lf 136350716772392) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1130538755930636302) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 9076861010750892507148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414894044227608610) (lf 100066832859176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172896167502018) (lf 7896071250339426730030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1130517866820010022) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 7305586274501646270484) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 1062931982680129558) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 139651667968076) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132676) (lf 1144050658216755272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 138005219033192) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835717) (lf 13690830915) (lf 1098969576328986662) (lf 112711552835717)) (node (lf 1098981675319459988) (lf 7084324435803647606824) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106488855) (lf 1130493675819008012) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 7305550241306580729868) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14429708439) (lf 1008913530995081268) (lf 140750776631366) (lf 14429708439)) (node (lf 1135012671898681516) (lf 783720898397323308) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523620447) (lf 1130538756333289492) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 6125057700878335901710) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 112161729380396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 9371900848231422787630) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 10402594872) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 81369766494228) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 1098968476816965668) (lf 10000375941)) (node (lf 7449468967) (lf 138553498501216) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 9371909876321398472788) (lf 1712209) (lf 1712209)) (node (lf 140753462198480) (lf 630578720528236552) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96217938911367) (lf 16913031292) (lf 114355115524152) (lf 96217938911367)) (node (lf 1107989974220161190) (lf 7084360464600666636328) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108003719927611542) (lf 1130533258238197772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805995245751) (lf 1153011673955860492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10067542152) (lf 1135017070347386952) (lf 1098992666073170000) (lf 10067542152)) (node (lf 17114325175) (lf 7896071249239915102252) (lf 17114325175) (lf 17114325175)) (node (lf 53332555800657) (lf 1130538756467507222) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224555201) (lf 891790796243009550) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100617059360903) (lf 123156980039726) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 1117002670830846004) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 107762542248004) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 81370840498196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 9002947946860493013028) (lf 4765048839)) (node (lf 532527) (lf 7084324430306089467934) (lf 532527) (lf 532527)) (node (lf 5839167571) (lf 698140414741495816) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 738665112659066888) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1225023080049508360) (lf 819747502097350696) (lf 8781541999571487998020) (lf 1225023080049508360)) (node (lf 1007677) (lf 7896071247040891846696) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 137998239203342) (lf 1827037) (lf 1827037)) (node (lf 17181909238) (lf 891789697939456012) (lf 17181909238) (lf 17181909238))) (node (node (lf 1581215) (lf 95668115193886) (lf 9076870070726705397868) (lf 1581215)) (node (lf 1728707) (lf 1144050656337707052) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 137999715991588) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 936826793724870670) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174537) (lf 109963377180726) (lf 31338833174537) (lf 31338833174537)) (node (lf 114362699792520) (lf 1117015865104793654) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449976939) (lf 1062958374113345606) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 738672809240461334) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 891795195497594902) (lf 1138821)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1144050657679884352) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 129752774836312) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 11677491246) (lf 882796793409601574) (lf 1138699)) (node (lf 64324987297813) (lf 963857187447881758) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1071941932593037320) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 936823496263729160) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 1153055658179723332) (lf 47832447049751)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1130494775867523092) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 7305577264003856629774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413531813) (lf 11274928168) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 9371810776238875213870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1062940781927301158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 6125057704176870785044) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 9076897045045469675542) (lf 2483101701)) (node (lf 130303739125925) (lf 2031694) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1117009269511323724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 1130537662727225452) (lf 17114718443) (lf 17114718443))) (node (node (lf 112161729912970) (lf 14227767363) (lf 936856480001851448) (lf 112161729912970)) (node (lf 65424767508519) (lf 1116987276862521384) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 137998104985612) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086115580952630) (lf 8707502790911056789516) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100615985488019) (lf 136352529645632) (lf 1107994367903989830) (lf 100615985488019)) (node (lf 4362592287) (lf 9371729710346070769708) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 85222217941014) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002305) (lf 7674584203072756809742) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 30239724216359) (lf 123156845821996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1117015864567922734) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 129752774836280) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 882795692824231972) (lf 13221666949)) (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 85221681618958) (lf 5436465225) (lf 5436465225)) (node (lf 17181819088) (lf 6124958618387998687240) (lf 17181819088) (lf 17181819088))) (node (node (lf 95668115988618) (lf 774706001822973982) (lf 129749620555832) (lf 95668115988618)) (node (lf 9076653868811560468630) (lf 1116991674909098024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1130538755796418572) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 8707610877302113878028) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 112163272900684) (lf 129749620686936) (lf 1269907)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 90170355810340) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9482770506747171569856) (lf 1107963581578018830) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8486322024707362447522) (lf 100067638165556) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 954862082686828596) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 140747421188116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 1062939679261392932) (lf 13355786375)) (node (lf 532521) (lf 9371720695450234617886) (lf 532521) (lf 532521)) (node (lf 14295916691) (lf 747682759421771784) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320661) (lf 747672310840082440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 900812295390167080) (lf 936856481612562500) (lf 12013707411)) (node (lf 1564861) (lf 7527172394363048755240) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1130512367651176462) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 936825694213242892) (lf 1040507) (lf 1040507))) (node (node (lf 15033958558) (lf 109961766567966) (lf 15033958558) (lf 15033958558)) (node (lf 55531042086981) (lf 7379517380278345973806) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 1130534359360454692) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 78072305614862) (lf 3211529) (lf 3211529))) (node (node (lf 2751766537) (lf 117659958689846) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 7822320312737077985344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 1130537660177088582) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 747680005273993238) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 936831191771381782) (lf 1138823)) (node (lf 15772000427) (lf 138551887888456) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 136352864256072) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 138005219033176) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 13087703092) (lf 936839987864404006) (lf 13624254603)) (node (lf 103915996881045) (lf 1117009266424315934) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 1130538755527983112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 140746615881736) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256777044238822162438) (lf 878307492130979886) (lf 8781587036667273412678) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 1117015864165269544) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1130512368053829652) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 6051207674188580175886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229469349) (lf 16644374568) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848834) (lf 9298059828740921819182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 738671709728833556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 747687704002871332) (lf 4630618117)) (node (lf 846771849111306380) (lf 16644735060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 1135043459230433356) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718383) (lf 1130538762238869612) (lf 17114718383) (lf 17114718383))) (node (node (lf 2080497675) (lf 14362894422) (lf 1098986069003108408) (lf 2080497675)) (node (lf 93696104730989123407855654) (lf 7084333443002902364200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130512367516958732) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672231) (lf 666609717644263436) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171532423) (lf 109956397858883) (lf 1153055658313941062) (lf 118208171532423)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130512368188047382) (lf 15101321431) (lf 15101321431)) (node (lf 17249067233) (lf 9076536752677232869390) (lf 17249067233) (lf 17249067233))) (node (node (lf 88859811120682653817520134) (lf 98967723868206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 7822239241346715402292) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 138005219033144) (lf 7449944167) (lf 7449944167)) (node (lf 3211577) (lf 891794095985967124) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1543577607) (lf 3277175) (lf 891802893152731172) (lf 1543577607)) (node (lf 1071961176664260774) (lf 6715371534432717832222) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 16845045787) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 7674485120582419595272) (lf 16443662547) (lf 16443662547))) (node (node (lf 122893) (lf 918821190502998046) (lf 17180590136) (lf 122893)) (node (lf 35737953542185) (lf 7379517376979811090472) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438565960) (lf 698140415144149006) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9150697582724241866934) (lf 140746884055052) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960982613777399830) (lf 16643637315) (lf 17180721240) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 954857684640317484) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321425) (lf 891802896575283236) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 882783598196326414) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 12080234548) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 1116998272918487094) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 140750642962500) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260741) (lf 9076861015148939018260) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 1098968476817358884) (lf 11208417415)) (node (lf 12282405043) (lf 1116988375703076894) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 882790748243132424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 74772696727560) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 92364211552291) (lf 107759119564868) (lf 7748434236364146507923)) (node (lf 2056381) (lf 8265042157312772997160) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 137998239465486) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 1153035863212032012) (lf 2056427) (lf 2056427))) (node (node (lf 417827) (lf 117658348077086) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 140754334023716) (lf 942147) (lf 942147)) (node (lf 3375377) (lf 1107963581578280974) (lf 3375377) (lf 3375377))) (node (node (lf 57727112224777) (lf 139650191573046) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 7822338327135587500096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 138002668650576) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244369) (lf 8707610882799672016918) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 1098960780235571222) (lf 155653)) (node (lf 92919941079177) (lf 117660629778496) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1117009268706017344) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 1071971070926241872) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205152082650513412) (lf 11275624488) (lf 891803990382542886) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 864777995108745246) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 1130517864806744072) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 882780300735184904) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136283283) (lf 1008898686447255592) (lf 140750642413636) (lf 117110136283283)) (node (lf 1466539) (lf 1117004869048827944) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1071941932995690510) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 1098955282677825548) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 94569274638376) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 7527136368864564609070) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 891803996086911014) (lf 1876163) (lf 1876163)) (node (lf 3162391) (lf 6051207677487115059220) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1071939182068957206) (lf 1335435)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1117010368754532424) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 130852286480488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 13087801408) (lf 1071947978161979430) (lf 1155085)) (node (lf 1098981675319574692) (lf 6420241649148895789096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426915254355) (lf 1130484879725854732) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975162455) (lf 6051171644292049518604) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 1062958370959065158) (lf 14429642899)) (node (lf 12685058221) (lf 9372080988917983051816) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130533258775068692) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 675618015336906766) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229436549) (lf 100067101294636) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 1144009971320078382) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 108862053597240) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 882786895388934164) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 936838887815708708) (lf 10000343173)) (node (lf 1062952877763625100) (lf 138552827412566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 139654620758094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960209) (lf 5239505895649074839560) (lf 16040960209) (lf 16040960209))) (node (node (lf 5301985295) (lf 2031683) (lf 1062958370958917688) (lf 5301985295)) (node (lf 135802505322663) (lf 1116988376374165544) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 85221547245580) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775308983) (lf 7674584201973245181964) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10134659209) (lf 1008916280780783688) (lf 1107999865461997648) (lf 10134659209)) (node (lf 17114341567) (lf 7379562415175108132908) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1130533258909286422) (lf 17114587295) (lf 17114587295)) (node (lf 141304224751809) (lf 9076545759876487626766) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 100616656707719) (lf 11677581358) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166964745) (lf 9371810779537410097204) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 1130517868833275972) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 936830093333495828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 936838889426518052) (lf 4764852231)) (node (lf 4362461229) (lf 1116985077168144414) (lf 4362461229) (lf 4362461229)) (node (lf 15101206729) (lf 1130481580922486792) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 738665109437841416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435924489) (lf 136350045593630) (lf 891820484265033796) (lf 5435924489)) (node (lf 1405158271937314856) (lf 7379562412976084877352) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 761931) (lf 747682759824424974) (lf 761931) (lf 761931)) (node (lf 140754200477940) (lf 8707745985290935238668) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14966579343) (lf 139654621323390) (lf 140753863868504) (lf 14966579343)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 17248821457) (lf 90170356072484) (lf 17248821457) (lf 17248821457)) (node (lf 3350935) (lf 891790797451083790) (lf 3350935) (lf 3350935))) (node (node (lf 3825541159) (lf 138550545711156) (lf 3825541159) (lf 3825541159)) (node (lf 114362699792580) (lf 1117009268034928694) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282128667113555558440) (lf 138001997561926) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260743) (lf 7305649325995941199894) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 882787997316579350) (lf 548883)) (node (lf 92919873962120) (lf 139650862661696) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939109294114947140) (lf 9371909865326282195008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 140754334384208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004101) (lf 11543273516) (lf 140748628885542) (lf 13490004101)) (node (lf 31339638464533) (lf 9371846796239801221150) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 137997836943368) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 891787499989942280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 878297596391964716) (lf 1107993268392362052) (lf 117110136283269)) (node (lf 2056363) (lf 7896161319033439420456) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1130485979774369812) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 1153051256375050252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274378863047984037892) (lf 105564391079976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 8265006131814288850990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 137999850078246) (lf 1892547) (lf 1892547)) (node (lf 3293463) (lf 675621313871790100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1098960780235964438) (lf 1089541)) (node (lf 7315234829) (lf 14227767374) (lf 7315234829) (lf 7315234829)) (node (lf 8117504253868195217548) (lf 963882476215320652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182222) (lf 17181925480) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 94567463469188) (lf 13691805772) (lf 140748629278758) (lf 94567463469188)) (node (lf 1499191) (lf 7379472340983537303592) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 747682759690207244) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 7674485122781442850828) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12282159239) (lf 864791188510081078) (lf 1062958370959196230) (lf 12282159239)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 140754333892628) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002361) (lf 738668407972724750) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526037914533249156) (lf 11543363628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 8265105211006091182126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 16845045816) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 81370840236052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 140748494667812) (lf 11074117765)) (node (lf 7449468943) (lf 139653010145376) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412365) (lf 9372081013107238862932) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181819116) (lf 630578721601978376) (lf 17181819116) (lf 17181819116))) (node (node (lf 783713206178758790) (lf 17046683715) (lf 114356189265976) (lf 783713206178758790)) (node (lf 1107989974220161174) (lf 7379508369780556333096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108007568553853078) (lf 1071941932861472780) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323415) (lf 7231871351402665394188) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269787) (lf 1144024264971190339) (lf 140751447851088) (lf 1269787)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 140754333909014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018081) (lf 936826793187803150) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005875364007) (lf 16644423726) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9298059832039456702516) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 138001863475268) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 1062930883168370708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9076734923155465437220) (lf 9597689991)) (node (lf 4362444841) (lf 7527046288075924013086) (lf 4362444841) (lf 4362444841)) (node (lf 7718215763) (lf 1130485978969063432) (lf 7718215763) (lf 7718215763)) (node (lf 68727329169461) (lf 9002749773083725561864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 864783498371137576) (lf 9002902928456405270596) (lf 1204243)) (node (lf 516123) (lf 8265006128515753967656) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643)) (node (lf 17181909236) (lf 891789699013197836) (lf 17181909236) (lf 17181909236))) (node (node (lf 1843359) (lf 98966650126366) (lf 9076897092324469669996) (lf 1843359)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1062939682415673380) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 936826794798612494) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999399) (lf 112162400469046) (lf 57728185999399) (lf 57728185999399)) (node (lf 114362699776136) (lf 9371954895824997842998) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449960523) (lf 1130533262130511942) (lf 7449960523) (lf 7449960523)) (node (lf 3391821) (lf 8707601875600417259542) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 891795196571336726) (lf 1204357)) (node (lf 7181017131) (lf 117661166649416) (lf 7181017131) (lf 7181017131)) (node (lf 114912724082829) (lf 918844280381472840) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 138004547862616) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033271307) (lf 13087653934) (lf 891803991590617126) (lf 5033271307)) (node (lf 99517816152213) (lf 136350045683742) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 1130534357481406472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 9076734907762302648328) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256632915856606773254) (lf 918841537910636588) (lf 936857580050448454) (lf 10256632915856606773254)) (node (lf 4362575925) (lf 9371900844932887904296) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 85222083723284) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 666610816082149390) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119098552453) (lf 116559507521576) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 900815588220796974) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130533259983028262) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 7305649324896429572116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 747687701855387684) (lf 4630585349)) (node (lf 103915460010125) (lf 16912449614) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 9298113888429124780108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 1108015258624950299) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891447050372) (lf 14228676692) (lf 107758045659192) (lf 918828891447050372)) (node (lf 65424767508503) (lf 9297933724652820332584) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 882790748511567884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672243) (lf 1152999579327774732) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171532435) (lf 1144019866924638272) (lf 140750776762438) (lf 118208171532435)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 8523604047) (lf 137998776074262) (lf 8523604047) (lf 8523604047)) (node (lf 17249067257) (lf 738668410120208398) (lf 17249067257) (lf 17249067257))) (node (node (lf 88858040197222780681601030) (lf 16644407340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 9298167915131978907694) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 138004547862584) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 7674728321559367811092) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3195253) (lf 882795693897973796) (lf 13221798021)) (node (lf 131403384938639) (lf 6346436652957855711262) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 137998775836694) (lf 6510223439) (lf 6510223439)) (node (lf 17181802704) (lf 639585917635510280) (lf 17181802704) (lf 17181802704))) (node (node (lf 95668115988614) (lf 878296495940796446) (lf 130849266401336) (lf 95668115988614)) (node (lf 35737953558581) (lf 9297969753449839362088) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 140747891376140) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957968363734) (lf 1153012773467504652) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269899) (lf 136353133649996) (lf 130849266532440) (lf 1269899)) (node (lf 4362592313) (lf 918828887218683948) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457315920) (lf 137999715598372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 140747018272782) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 105565196386356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 136351522078772) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 1062930883168501780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 1107975676206186532) (lf 10134610055)) (node (lf 1369129474180087848) (lf 7084333437505344225310) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16309215443) (lf 1130494775062216712) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 747672311913824264) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161191059) (lf 900812289283219496) (lf 8707800059272789360708) (lf 14161191059)) (node (lf 1548467) (lf 900812289685913640) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 936825695286984716) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 112160789856286) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 7527091332868290822190) (lf 46734412128261) (lf 46734412128261)) (node (lf 843843) (lf 1130537657895387172) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 1062927584633487374) (lf 3260681) (lf 3260681))) (node (node (lf 7046766629) (lf 123157516910646) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 1117002671636152384) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1130538759688732742) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 7305658333195195957270) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 9076734915458884042774) (lf 1204359)) (node (lf 11745452171) (lf 139651399532616) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1135017065582280776) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 17180876888) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 12214362166) (lf 936839988938145830) (lf 11476787339)) (node (lf 134702859460773) (lf 9298113863140357341214) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 140747891343368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1098953083654569992) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965446) (lf 900827139535339566) (lf 9002947965552190685254) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130517865612050452) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 6124994650483552600078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905424130181) (lf 138549740404776) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 9371846805035894243374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 7305658332095684329492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 747687705076613156) (lf 2483200005)) (node (lf 1062952877763674276) (lf 138552693194836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556295) (lf 136353669611598) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485231) (lf 140754334613612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5301723147) (lf 15033720928) (lf 140750642249784) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 7379481348182792060968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 936833944040112140) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672215) (lf 6051207673089068548108) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 954873077803057219) (lf 114356189331536) (lf 118209782210711)) (node (lf 8523341871) (lf 7084369473998944649260) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130517865746268182) (lf 17114603743) (lf 17114603743)) (node (lf 17249067201) (lf 747675607227482126) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120685952352403462) (lf 100067235512366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 7379562419573154644020) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 17181925432) (lf 7986815079) (lf 7986815079)) (node (lf 3277113) (lf 891794097059708948) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3309943) (lf 8707755005684329529380) (lf 2617319431)) (node (lf 1071952929991475342) (lf 7084306415907579953182) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396644407632502292552) (lf 129752774959212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443662515) (lf 639585919782993928) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435940877) (lf 86866653634590) (lf 134148204068920) (lf 5435940877)) (node (lf 11511056563710617616424) (lf 819747496393097256) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1549287205854937160) (lf 1130485979371716622) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9372063017957162926262) (lf 7305793435686459179020) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960982613777399822) (lf 139646433083459) (lf 1071986461069115480) (lf 10551960982613777399822)) (node (lf 565315) (lf 136350985207852) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 1130512369127571492) (lf 17248821471) (lf 17248821471)) (node (lf 3260675) (lf 882783599270068238) (lf 3260675) (lf 3260675))) (node (node (lf 2751782949) (lf 116560312827956) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 140754334285892) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293509) (lf 1153055654958497812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 140748495061028) (lf 13355901063)) (node (lf 12148170899) (lf 9371729702649489375262) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1130511267736879112) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 74773770469384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 954855485616750627) (lf 1062957271447437380) (lf 1220629)) (node (lf 1564851) (lf 1117002670025539624) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 85221681463310) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 76972793987084) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 123155906297886) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 8264961095818015064110) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 91269867438118) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1098956382189453326) (lf 3457297) (lf 3457297))) (node (node (lf 3825541129) (lf 109964048269376) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 114359612014672) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342673) (lf 882787994900561942) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 1107967979624529942) (lf 286725)) (node (lf 92919873962120) (lf 123158187999296) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 9371900858127027437632) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 1130534362313244752) (lf 15906726093) (lf 15906726093))) (node (node (lf 11342520455) (lf 11274838056) (lf 91265371144230) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 1116998271307874334) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 85221278679048) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 1153029265873731592) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147925125) (lf 1008913530189774888) (lf 1062957271447568452) (lf 12147925125)) (node (lf 1466523) (lf 9371864816135868874792) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130534357884059662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 1107962482066784268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29140078370853) (lf 95668786282536) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 864786791201767470) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1130512369261789222) (lf 1876131) (lf 1876131)) (node (lf 3211543) (lf 6124994653782087483412) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1098960780235833366) (lf 1597579)) (node (lf 7315234859) (lf 16644669516) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 9298122893429356281928) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 138004682096744) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 13422362691) (lf 140748629147686) (lf 5167751181)) (node (lf 1098981675319574676) (lf 6641602578033813061672) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232775721031) (lf 698140415009931276) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826975162423) (lf 6124958620587021942796) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 1071965570348023878) (lf 10671546503)) (node (lf 16980091061) (lf 7084333445201925619756) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130534358286712852) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 675618016410648590) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 105564659515436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 1117009267498057774) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 138001997414456) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 891794094777892884) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 90165859516452) (lf 11074084997)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1117010369559838804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936145) (lf 630578718380752904) (lf 17248936145) (lf 17248936145))) (node (node (lf 43433863667727) (lf 2031811) (lf 1098987168514752568) (lf 43433863667727)) (node (lf 135801968320663) (lf 9371729708147047514152) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 137998105378828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421719) (lf 738667310608580620) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237129) (lf 136352864206915) (lf 140751447720016) (lf 1237129)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 1153012773601722382) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005875314855) (lf 116559910174766) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 900818886755680308) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 107762542116932) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 9002947938064399990804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 8707800041680603316260) (lf 2617434119)) (node (lf 385069) (lf 9371702681051725103134) (lf 385069) (lf 385069)) (node (lf 123159329734856) (lf 698139315229851656) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 7674584199774221926408) (lf 2007157) (lf 2007157))) (node (node (lf 663565) (lf 1144021518340046878) (lf 891820485338775620) (lf 663565)) (node (lf 516157) (lf 864783492666884136) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1130494775464869902) (lf 680011) (lf 680011)) (node (lf 140754200477940) (lf 1153029266142167052) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 105014031999119) (lf 92369580261406) (lf 1108015258624950376) (lf 105014031999119)) (node (lf 1630403) (lf 1117015864433705004) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 137999715860516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3416479) (lf 891790798524825614) (lf 3416479) (lf 3416479))) (node (node (lf 2751782921) (lf 139650057355316) (lf 2751782921) (lf 2751782921)) (node (lf 936859236700815496) (lf 9298113876334496874550) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621353597059530792) (lf 108862053875782) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3293511) (lf 7674584207470803320854) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 1153029266813255702) (lf 77978150488493595035746308)) (node (lf 11342758024) (lf 112163608428616) (lf 11342758024) (lf 11342758024)) (node (lf 100344237589254090412032012) (lf 1117015865775882304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 10402725976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490266249) (lf 13087637548) (lf 7305793449980110340134) (lf 13490266249)) (node (lf 64325255864357) (lf 1117004868377739294) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 1062934733338279944) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1153030365385375752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 864785697394393132) (lf 140750642544708) (lf 954862087049461892)) (node (lf 2056347) (lf 8265096200508301541416) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 738675560972320788) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 6051198666989325418510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414891845003001860) (lf 109962437656616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1116998272381616174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 91269867831334) (lf 1892515) (lf 1892515)) (node (lf 3326231) (lf 675621314945531924) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3228003) (lf 1107967979624923158) (lf 872488965)) (node (lf 59926403915789) (lf 14362001486) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 136353132691532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 1071986464089030764) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112159649513604) (lf 639043) (lf 9076861025044543668262) (lf 112159649513604)) (node (lf 34638441930775) (lf 7527046293573482151976) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386258998) (lf 639588118806249484) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14429642887) (lf 100060793167926) (lf 1071965570348154950) (lf 14429642887)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 1130493676490096662) (lf 6376054863) (lf 6376054863)) (node (lf 17249067261) (lf 7231862345302922264590) (lf 17249067261) (lf 17249067261))) (node (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1117010367009701934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 10402725944) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 1098959680723943444) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 61026049777679) (lf 16913465468) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 1117015867252277334) (lf 5436465229) (lf 5436465229)) (node (lf 15973843152) (lf 1152998479547695112) (lf 15973843152) (lf 15973843152))) (node (node (lf 86871016292486) (lf 17047249022) (lf 1098992666072973368) (lf 86871016292486)) (node (lf 1107986125593821334) (lf 7822230227550390878248) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 1130534357749841932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 7305658327697637818380) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 253979) (lf 1144024269602144328) (lf 9076861048134287851600) (lf 253979)) (node (lf 17114325167) (lf 1116998272247398444) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 747687708499165220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018049) (lf 78071231610894) (lf 17249018049) (lf 17249018049))) (node (node (lf 127005338427527) (lf 138550143057966) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 9371846808334429126708) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 1071938082557329428) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 1153035864822644772) (lf 10134560903)) (node (lf 368681) (lf 774706002561171486) (lf 368681) (lf 368681)) (node (lf 14430150867) (lf 738675560167014408) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 747672308692598792) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675923) (lf 878307491728326696) (lf 1153030369411907652) (lf 1543675923)) (node (lf 1007679) (lf 1116998271978962984) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 8707754992490189996044) (lf 2056315) (lf 2056315))) (node (node (lf 15101075615) (lf 100066161770526) (lf 1153056760375722092) (lf 15101075615)) (node (lf 46734412161093) (lf 7379508373079091216430) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 1130533259848810532) (lf 827459) (lf 827459)) (node (lf 3383707) (lf 9076734911060837531662) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241161) (lf 12214452278) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1144050657008795702) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 9002749780780306956310) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 8707754997987748134934) (lf 1335429)) (node (lf 11745468587) (lf 123158724870216) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 954873077803106376) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484301) (lf 138004682096728) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 12080021539) (lf 891803992664358950) (lf 9597722763)) (node (lf 134702322573477) (lf 1134993975838097438) (lf 134702322573477) (lf 134702322573477)) (node (lf 990909030104334484) (lf 1098963530357309448) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 1153035862943596552) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10256777031044682629126) (lf 94568939372588) (lf 936857581124190278) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 1117010366607048744) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 137998641856532) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 666610817155891214) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 7822320302841473335342) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 1071947981182058534) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 7674584206371291693076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 130304812884133) (lf 17046683726) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806791) (lf 1117010369022967884) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718439) (lf 1108015261108060268) (lf 17114718439) (lf 17114718439))) (node (node (lf 112161729912964) (lf 14362001443) (lf 107759119401016) (lf 112161729912964)) (node (lf 65424633258007) (lf 9371720700947792756776) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 1130511268005314572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775538391) (lf 666609714423037964) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782145171) (lf 1144021520621748288) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 4228309023) (lf 7379508371979579588652) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1130511268676403222) (lf 6375989279) (lf 6375989279)) (node (lf 141304358969569) (lf 738668411193950222) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88859811120685952419553314) (lf 138550008840236) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964805) (lf 1144050656471924782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820014244) (lf 138004682096696) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424567) (lf 882786896731209748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3162487) (lf 7674737337554715590692) (lf 1105927)) (node (lf 131404458745999) (lf 6420223629252828135454) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 137999715434523) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 7231763262812585050120) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 783713201077731358) (lf 134148203937848) (lf 783713206178758790)) (node (lf 31339772813353) (lf 9371756729744811786280) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 140754333827084) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372063017957968363702) (lf 882782497342423052) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 116553870327875) (lf 134148204068952) (lf 1302559)) (node (lf 1441187619047702584) (lf 1117004869317263404) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 882795697320525860) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3187075) (lf 7305793436785970806798) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 109963242962996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 1117009267900710964) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 1098959680724336660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 140748494929956) (lf 11208351879)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 85221278416904) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 9002758780282980319240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 900827139132686376) (lf 9002947964452679057476) (lf 12013723795)) (node (lf 1548459) (lf 7822320299542938452008) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130517865209397262) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 8707800028486463782924) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 10603839518) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 819750794927980590) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843811) (lf 1130538757407031332) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 1071934784022446094) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 16644489270) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 9371846814931498893376) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 140754334302278) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 747680007421476886) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1153035863883120662) (lf 1335431)) (node (lf 15772016811) (lf 13690847308) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 1144024264971239496) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 17181925464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 13087719478) (lf 9002947947960004640806) (lf 13624270987)) (node (lf 134702859460757) (lf 9371909846634584522782) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653250196) (lf 140754333794312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260759) (lf 140746616012808) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517546408279781031942) (lf 918841538044854318) (lf 9076734941847163109446) (lf 84023517546408279781031942)) (node (lf 12953559221) (lf 9371954888128416448552) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 137998642118676) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 675618013189423118) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 139649252048936) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1117004869451481134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 140754334040102) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 747678907909849108) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 1062944631225090188) (lf 139652204838996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61029271330887) (lf 1135023662652096590) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773452463) (lf 1130537662861443182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080497671) (lf 15033172035) (lf 936857579513495608) (lf 2080497671)) (node (lf 93696104730988573316399126) (lf 783718699374067752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1130517865075179532) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672183) (lf 675616916899020812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782145159) (lf 954873085252239432) (lf 1062963868517204048) (lf 118209782145159)) (node (lf 8523341855) (lf 7379517379178834346028) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 137998776336406) (lf 15101321375) (lf 15101321375)) (node (lf 141304358772929) (lf 7674593210272011567118) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 100617059377319) (lf 105564793733166) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 7527136372163099492404) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 891820488761327684) (lf 7047274567) (lf 7047274567)) (node (lf 3309881) (lf 9002902902068126203924) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4764803079) (lf 3342711) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 1071961176664260750) (lf 7379454321087469649950) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085556937) (lf 698134917183275016) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 639585920856735752) (lf 16577880275) (lf 16577880275))) (node (node (lf 122889) (lf 954849988058832926) (lf 17180721208) (lf 122889)) (node (lf 1405158271937331252) (lf 7896026211044618059816) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549291054346977352) (lf 738668406630473742) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9372058511608756486326) (lf 7674728317161321299980) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671546511) (lf 963886881576763476) (lf 1108015258624950360) (lf 10671546511)) (node (lf 581699) (lf 1117009267363840044) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 936838892849070116) (lf 141302345474257) (lf 141302345474257)) (node (lf 3285391) (lf 9002893891570336563214) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 117659824472116) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 1117002670965063734) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 936857584546742342) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342661) (lf 6125057705276382412822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 9076861023945032040484) (lf 13356032135)) (node (lf 16308936883) (lf 7084360459103108497438) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369429) (lf 891797947497889800) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028053) (lf 7305793433487435923464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981059645083369476) (lf 954870334661230632) (lf 1071964470836396100) (lf 10182981059645083369476)) (node (lf 1564843) (lf 9298059825442386935848) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 137998239596558) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 1062926485121859596) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 16644292638) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1116992774823395374) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 137999849816102) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 140747018665998) (lf 3195157) (lf 3195157))) (node (node (lf 7046897705) (lf 112163071557696) (lf 7046897705) (lf 7046897705)) (node (lf 59928551710789) (lf 954868679756595264) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429613) (lf 138002668781648) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424597) (lf 891795194289520662) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 7305793441184017317910) (lf 155655)) (node (lf 11342758052) (lf 16644571200) (lf 11342758052) (lf 11342758052)) (node (lf 59929625468997) (lf 8265105220901695832128) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726061) (lf 1130537660848177232) (lf 15906726061) (lf 15906726061))) (node (node (lf 13490004103) (lf 13087604776) (lf 91266444886054) (lf 13490004103)) (node (lf 1482805) (lf 9371810767442782191646) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 137997836812296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 7674737322161552801800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 1144006672784883747) (lf 1071964470836527172) (lf 14295408773)) (node (lf 2056371) (lf 1008898681950814248) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130537656418992142) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 140746884448268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 7822284274044454305838) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 936839992360697894) (lf 1925351) (lf 1925351)) (node (lf 3227927) (lf 675621311724306452) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3539297) (lf 140747555405846) (lf 1597587)) (node (lf 3020201997) (lf 138552156323916) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 9371909869724328706120) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 138005084799080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835723) (lf 13423370312) (lf 1071947978162110502) (lf 112711552835723)) (node (lf 1098977826827436180) (lf 6715389554328785485864) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426915254343) (lf 738675560435449868) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 7231763265011608305676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282224791) (lf 900818886352863267) (lf 1098987168514900038) (lf 12282224791)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1130537656821645332) (lf 6510338127) (lf 6510338127)) (node (lf 9445881521099197104318) (lf 9076473702282449567758) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526040113757855906) (lf 109962706092076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 9298113871936450363438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 138002668585016) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 936830091722686484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 90166933258276) (lf 13221568645)) (node (lf 3154436111) (lf 16644833376) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929432590) (lf 9298122900026426048596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248919761) (lf 7674476113383164837896) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938911371) (lf 16912449603) (lf 1107994367903711288) (lf 96217938911371)) (node (lf 855784546461073558) (lf 6715425583125804515368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108007568553951382) (lf 1062934733606715404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421687) (lf 8707601870102859120652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220745) (lf 136352865214536) (lf 1071971067906293840) (lf 1220745)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018385) (lf 1130537656955863062) (lf 53332690018385) (lf 53332690018385)) (node (lf 17249050817) (lf 882783596854050830) (lf 17249050817) (lf 17249050817))) (node (node (lf 127004935774343) (lf 117659421818926) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933703852101) (lf 7896107282434980642868) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 138001863344196) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 1153035863748902932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 8781587017975575740452) (lf 4764917767)) (node (lf 385065) (lf 6420241643651337650206) (lf 385065) (lf 385065)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 738665111585325064) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 663561) (lf 774711505823563816) (lf 8707755023276515573828) (lf 663561)) (node (lf 499739) (lf 7822284270745919422504) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 85221681070094) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712122612) (lf 7674737324360576057356) (lf 16712122612) (lf 16712122612))) (node (node (lf 8191210140077751713934) (lf 94568603549726) (lf 140753863868520) (lf 8191210140077751713934)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 90170356203556) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 9076689875064563744782) (lf 3449251) (lf 3449251))) (node (node (lf 7046766631) (lf 105565330604086) (lf 7046766631) (lf 7046766631)) (node (lf 110514207752328) (lf 1117010367546572854) (lf 110514207752328) (lf 110514207752328)) (node (lf 1621353596925313064) (lf 138001997692998) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3342663) (lf 738672808166719510) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 7674737329858134196246) (lf 1106053)) (node (lf 11342741640) (lf 13422411848) (lf 11342741640) (lf 11342741640)) (node (lf 100344827939109294114947084) (lf 1135043458425126976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 16845176920) (lf 16980484325) (lf 16980484325))) (node (node (lf 900812293645844612) (lf 11678277678) (lf 882796792335859750) (lf 900812293645844612)) (node (lf 64325255864341) (lf 9298077834343338311710) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1130533257969762312) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 936823495189987336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 878307491996762156) (lf 9076861041537218084932) (lf 1237015)) (node (lf 9224227824150015983770) (lf 1117009267095404584) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 666610813934665742) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044026257412) (lf 112161460944936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 9298023799943902789678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 137999850209318) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 9002686729286012026900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 9076861016248450646038) (lf 1409359877)) (node (lf 95119232770189) (lf 15033172046) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1144026463994495052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 1130534364192292972) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828891447050372) (lf 1597518) (lf 891820483057057848) (lf 918828891447050372)) (node (lf 31339772698647) (lf 7822194198753371848744) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 85221546852364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 639588119879991308) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14429905047) (lf 900827140743299136) (lf 1098987168515031110) (lf 14429905047)) (node (lf 4362592303) (lf 9297942734051098345516) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 1130494776001740822) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002337) (lf 7305649321597894688782) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9371909855430677545006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 16845176888) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 140747420925972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 96218744414351) (lf 17047683198) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 1135043460572610656) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753462198480) (lf 5534662808028219293704) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95667109314694) (lf 774708756708950046) (lf 6980042808) (lf 95667109314694)) (node (lf 1107989974220062870) (lf 8264952085320225423400) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 1130537656284774412) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 747674509863337996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 112155421147203) (lf 1153056758496673872) (lf 1302683)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1130494776941264932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248821441) (lf 78072305352718) (lf 17248821441) (lf 17248821441))) (node (node (lf 6715398561535624495238) (lf 139649654702126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 918833285265195060) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 1098959680724205588) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 90166933520420) (lf 11208302727)) (node (lf 532525) (lf 1116987276191432734) (lf 532525) (lf 532525)) (node (lf 16309199059) (lf 1130493675550572552) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028083) (lf 7674593206973476683784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 900812289282998307) (lf 936856480538820676) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 9371810772940340330536) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 891797947900542990) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 1153030365653811212) (lf 1024123) (lf 1024123))) (node (node (lf 1843393) (lf 105563719991326) (lf 1153056760912593012) (lf 1843393)) (node (lf 42336097181701) (lf 7084369475098456277038) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 1071946881670430756) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 1153035863346249742) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 116560447045686) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 900825483825446976) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1130534361642156102) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 9076536757075279380502) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 9002902903167637831702) (lf 1597573)) (node (lf 11611234443) (lf 16644636744) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 963880277192065096) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 138005084799064) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 12080144436) (lf 9002902911963730853926) (lf 11476770955)) (node (lf 134702322573461) (lf 1144001175227056158) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 1130537656016338952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 74773770731528) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044239291965458) (lf 107213927071788) (lf 8707800060372300988486) (lf 10256777044239291965458)) (node (lf 4094074925) (lf 9371909852132142661672) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1130511268542185492) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 9002677718788222386190) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517145063557) (lf 123156577386536) (lf 99517145063557) (lf 99517145063557)) (node (lf 43435608825863) (lf 7896107279136445759534) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852597349) (lf 1130534359494672422) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 738671708655091732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 7674593222366639472676) (lf 2483134469)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 9298167931624653324364) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1108015258960576620) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 14362001475) (lf 1062957271447273528) (lf 1171471)) (node (lf 65424633159703) (lf 6715398561528040243240) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 891797947766325260) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538359) (lf 666609716570521612) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985488007) (lf 918844280247222339) (lf 9076897071433748742214) (lf 100615985488007)) (node (lf 8523341879) (lf 810742496161595436) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 891795194289283094) (lf 8523603999) (lf 8523603999)) (node (lf 141304358969537) (lf 8781388847497343172622) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88859811084653856798556166) (lf 139649520484396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 7379517383576880857140) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 138005084799032) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 882786897804951572) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 891802892078989348) (lf 1006706695)) (node (lf 855780147877691534) (lf 6641584558137745408030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 137999849668635) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 7305550239107557474312) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739465) (lf 900806791725080606) (lf 135247849783352) (lf 1006739465)) (node (lf 35737953558569) (lf 7084369471799921393704) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 698139315632504846) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9372063017957968232630) (lf 936825693676175372) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551960965571011592206) (lf 117653516173379) (lf 135247849914456) (lf 10551960965571011592206)) (node (lf 17248559295) (lf 9371864818334892130348) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490641) (lf 1130511269615927332) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1117015864970575924) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 140747421319188) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1062939679261524004) (lf 13355835527)) (node (lf 7717969971) (lf 7895990176750040891422) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 137997836550152) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 936823494652919816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 918841537642201128) (lf 1153035866970128452) (lf 14161207443)) (node (lf 1548443) (lf 7896107275837910876200) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 85221681332238) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 9076734909961325903884) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 116558836432926) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 7822239238048180518958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 140748495478820) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 1098956382189322254) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 138550679928886) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772246155) (lf 918839882334961728) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 114359611883600) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 747680008495218710) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 82470352125974) (lf 1597575)) (node (lf 15771984011) (lf 116561923440716) (lf 15771984011) (lf 15771984011)) (node (lf 121510062301325) (lf 9298113886230101524552) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 129752774836328) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 12886237248) (lf 91266445148198) (lf 13624500363)) (node (lf 134702322458773) (lf 1144050655398182942) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 698136016963354636) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 9076861008551869251592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671546515) (lf 95662746656814) (lf 1153035867104346182) (lf 10671546515)) (node (lf 12953559213) (lf 1135043456814514216) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 137998642249748) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 7305586271203111387150) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 963865983540903982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 107762541953080) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 747678908983590932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 1153012775078117412) (lf 4630814725)) (node (lf 1062952877763674252) (lf 123159664394326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 136353803845710) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 140754334679156) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154370575) (lf 15033983072) (lf 108857557303352) (lf 3154370575)) (node (lf 135801968418983) (lf 7895990182247599030312) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 85221547114508) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440087) (lf 6125057699778824273932) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7896026205551422750854) (lf 963880277192015907) (lf 1071971067906162768) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 7822239236948668891180) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 137998776467478) (lf 17114587351) (lf 17114587351)) (node (lf 17249050873) (lf 747675609374965774) (lf 17249050873) (lf 17249050873))) (node (node (lf 96218610196615) (lf 109962840309806) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453641) (lf 864790089736650804) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1130512371275055172) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1153030366190682132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 1071961176664227982) (lf 7527028273677414498334) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 1130480481410842632) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1152999579059339272) (lf 16577880243) (lf 16577880243))) (node (node (lf 663567) (lf 963857187447791646) (lf 1108015258624950328) (lf 663567)) (node (lf 1405154423445291048) (lf 8264961092519480180776) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549291054346960968) (lf 738675560569667598) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 141303956300021) (lf 882782498684698636) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14966579351) (lf 1135030262339436640) (lf 140753326932056) (lf 14966579351)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 936838890701586468) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 1153029266276384782) (lf 3293443) (lf 3293443))) (node (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760168) (lf 1130517868967493702) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3162439) (lf 738672806019235862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 1153055656032239652) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 819741998834958366) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 1130512367248523272) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028021) (lf 7674728314962298044424) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925139) (lf 963862685005709347) (lf 1098986069003272260) (lf 12147925139)) (node (lf 1564827) (lf 9371846801737359360040) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1062934733740933134) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 1098955282677694476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400995) (lf 138549069316126) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 9371765740242601426990) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 882796796832153638) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 9076861011850404134926) (lf 3277077) (lf 3277077))) (node (node (lf 7046766601) (lf 12885540928) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 136352327385152) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1062963871671484496) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359063) (lf 82469278122006) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p36889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c1ce530380a2052296bd2d70f614b0e157828f0f6e4b0a980c5bf055e4b0c93392f4a5ff1f7c97ec86125f71dbc04152f9a38a1f8297bc81b0f5d4bd62ca85e2a5e7163c31f52f1a5da178a977c5e307364bb692c8832a5d709240db525d86b6168c23f837889970d941ee925c8993132427984caa5d301f48f152e788da131a972c6570b5e1642971c1471f294b862408378a5bf4b44969d2d30231460e1b19182a5bb016408c800301054b6e0249286a5b30adc96152d78f8a20f42ef52d586ba0e7408a92d3a5721f8a968c5c7095a0e72967d2af00ba4b3641d92cb81064b2640d8774859f174c03883ac859b0b3417d82cea58f010494c524f82e6493a962c68f04fa1a4a961c175257d4b060ba82b103d606e493385e4a4df05d40f481b724de020a95fc5bf00ca06e21d3c365074d4af60ba80ed055e06e408c92bb8f5a4ae64258788a56f01dc1d542a9832e042c153c2a905e60a9a8e1c07d23854ad60948541098d4ace27784e906921c9234cc6bd0f011a4e34c85810d254ac622e851708654abe2de85e2a55b1b7c83652ab8b6606b2954c48b0a094a9e04a80aaa54b195c34852a38cae16bc34852a18c7e193294fc345058d4a763e2883c831705cc01b822d03154a6e32b928ca533025405746db8dea1bcc3a846d78dae162436d529782fa075e2ea81d6a52b0d048ec5293819e085c04a8240a5230d8c28a851707211f0e17787d10f854a3e43b87b590be1ed2946c5cd0e3e1b52945c23b0486085c05652898daa1b4c16284c4a50f0254056528582a602b2941c46f0cc54a063f0885390c6214a93fc095019949f60bf8217005149ee15881b8a4f300742c852778b960e6e1ae839aa4eb0d74034839ca4e709e4187527182fa17442c8526f81a61dba3cec79d24db218c3b847b390ae1eca935c5e124d306dc933c0d3106549963ef88610edd498e1eb83bd18fd498610a8256a4bf36dc1458d268ffb217c3fe525d808e0e3a433c5910dee1974282476590ce1d9440f854e8dfb143437e437786b60dda92dc35d0731496643087dea4af0ac456c525582e6062a37fc6ef0dfd494637b9250a4a70d6c2cc83c906ed494632c8504a49f0a2c2cd803b031949362cc83cd0bc5492e0ba8065055e06dc3dbc2df0f4e21843db52498d161c3a923c1290a82059a05ac543069e1c9a058c0b1002202d2922c51b06f610aa921c6f50a7e1b3c3925241829a0ce4062815aa47f117c329523d8d0e19d42c8523b863617fc3815239904620943e6473d8a761cf291bc6f30a3a19f4389473d8dea1cf491ac3430e4d48ce25987670f251c4628f8710a4631bcc38787110cae16a42c8522f80a20e2a013c475004e006c26384c50ba60eaa3acc021003615040664757801a1d643ab522d8be20fe21d7c07b075d48ae37a86b30e4a13cc33152298aa21c6c913c87110390ebe1b284c10ba60eba912c34d0e51488e2dc85e48f77166c0c5478186921c8a3b0c7610f01123616584c704f211b4086448989121234282475d8a8a05c23aac7b70f761d543ae885510721abc2b585e2a3fb002400091fca4430a04187521f8a3610ba90ec6850dcd486e90087b8a43320e423d880b8eba202c26d5217944a02944d947298dea1ca290ac84b0f75484e1b1817b00a600a2908c46d0a09483e14a829b061d48362d584230721482e90485e2a36b001c00091b48efb218c3be484590c22112682c31d02e1340e6828d030a0948269008834a40f16cc029838c8fb7206c3ed52058b9e0eba8dac0fd236a136a901c8092403218c3ce51ff82ba03423d2c0f1061d1d8e3b187a48143054c05051fd8b32178c8d88378a3f720e48fcc84b101547de04e80cca3eb0a3c5ea51f386ca0ea28f8c365075547be2e791ed8bae09628f1c36523c547ae14a85b10cb61a5a8eec19300511e3e8ee878ea3d3189412e51e7888646063b487948edb1db43c746fd8dde1bf23fad1810fe9479637a81d70ba2175439451e38bae0eaa8f0c5d503a9477e0be81d6a3bb21cc40e51db8202041c01451d9842a09728ebc51b092947561b283aea3a70d948e8c5d7075d473e0be85d703ad1dfe3ae877f01f91fc643987f0a39b212c3bf484190ae21028e5c6570d1d472628b842aa36b46d43be51c78de61c428e2c8630fa9470e2eb81d48fff21cc3ff47698ed21fd23b6c76d103a15428e0d17d103d201641288048ecf1d9c40151bf930205a450551bd8fb6206c3d151bb863e46728dcc4db236f1f548dac86310111c8e37a8722a367178c8d8c7d510c620d28d7c14f02a603328d6c33306762e028d5c21504b146a610a861f032a08ea8d3c57d0da946962e686d4a34721c443251a185a20c0c130519f82fe0604187519d842a08fa8cdc7a710c21f4a8ccc3f50a09465e17a8258a32b1bcc19386210e25464e035808f002203328c2d18506a946460c883230471463e1b383690a094636054819d0481462e13c9186a3130c5450c5187842a0c8c1875185a2fa1f228c1c5af071d1f3e3cd80d390c21e9a068c0d10032034a3b5c76b0f9d20a63aa88290af546064288878a2ff11b424b517d90d2219a8bdc06b019945e6439878ea2ef21ec3cbc8250f2d21c64398870a2eb0c8c11d47c790e221cc3e351738a4e14ac54945558a4e15422a9c3f3085113862aa84e10aa545c62fa83090a09) (ReplayFast.packedGroup 6 0x49342f1904f0b260f74265847b09b6419e24f84ab059e41aa2b5c56b06a6478c0ea4f9580e247c22b5d063208607540be90611fca0d4c04683dd2386413c155835b20da4b048338f950ad6413c831904303fa0d4c36f814709324dd27cac17d03aa0d4c827835b23860aac83190611fca3e542b5d06b0b7612ac2b592e2a583418c0fe83530b7248a49714f95a0c641847f281d502fa470c155904f0b3241b41ad8353028e3e549b6935d0cae127c35652bd807a39923c4c1e70f114ab603892a98b9e47c28f1c07123c549ae2d5933ca3170d148c5526982ba032a912c7c50f6141a60fe85e08eeb07ac3ba41d586a6051c0ea4ec387ea10ba3efc1e702ea488c12492688d5b1734356478982ea0924935438f8a7e48920eacf9520c641542de904320c2075481b81eb255a4aa20ead05520c6410c83083c11f2a16f41ae835302fa01bc9568fe501da12a4761839d20d61f7c3f185d510c2212c403878909b64d2c23d848309020aac834904f03aa16bc1b18047011a0e3a956c14506a54aa67f284a9257948a601e924d23623992902c1eb2585200e2738803096547860f5927b23a3499c2f1506582fa0b148f04ec386ba4b7a3c6c78d023139961ad859925c1357e019808288f30d7498640f7a4a2141407b847890bb008408640f381e61412247c48f255120560ba824d036d1e9e242837986b60de23c1c17503711dd60ba85bf26a51dce192830e8eab05d49bb824d26111ab638f86d283af01e40be82c503ad10962d4931686a739948308815093e3b0c82a906307b207fc6af9043041e0d4c7f284c120d61ab43ea903700b64c5493d87b10f8a1092356d04306a604bc7f244258b761d54407883d10ba136c26e92230a121ab21a9c49f1d86415483183d903fe01641a9903702ea16fc98a9301037241943d3933b25f90d4e02c849f1d86415483183d903fe05f48e182ab0ee63e541a98083084a00cc827435385560164831849f07b207fc6af87770eea1dbc3e2881b10c2203c41e885d0f7a1e0c26d84dd24460b8408d850906a614ac356922920d61b0c3678b208ee7016442f877326953b0e83183d906ba16f402e93930739218e2cb92ae90bf00bc0414815a55a0d948318e6520c20f64821881507d6218c7618fe500f6217c03d9063075e41ac2dd91d3258240da761c3651d8640dc03e91d09d87418c1ec81ff2602419407093391d85218e83190611cca4ab41b283d91f2a052403d885f00f600bc1b2906303fe020c3bb87c5107a488c9029066902b41847329063041e4ab41b283d903fe2bdc4318fe500f605041d68f950bae00bc81b805b1029218e1b284ab20d6174c43183aca61b12a41ce52ad9cca4154831906107d20f640ff820f15f62bdc25484a71fca41ac0a08f95005e4b3c2cb92ad20d14bae0ba92ea902b0d9483181ff01061ddc3ba87c5103620f43d79223102a419c2e783ac90bf016c8e89036902b418c03e8077206e4c3479848039006217c40a530d8b7e4c32996c07723a935862cc85b90bc1357603e91d2884b01441b1817d1ac2357406e80e11e623b0c03a8095265a00a4212841701e64cca9cbd1b1255d4e562dd85e0a53b4a743bb5393a0c60f142de81ff0fca1f7c40d886110761dbc041933b25ea419299ac4bd266920c63d8857b0f8a20c21d5c36507554d1e1b2807b09820eb2431c077268d20ae317857b108e218c415539180ca4af29c7c51b092d0eae1d883aa8d5b1ab41708333271b14a4914538b891e05229c4c5e90c5d20fe431883e8f6f07a415887b724f5212642b8848a70f08ac2cf840926994e1601080d4a7074af4971484f8c5e1ec43e2884e8f7f21cc3df82ee8ee71e244258772a70303b49bfc481007a03f29bec48309b54c360ba81e526194dee32b86d2a6cf12a49b35379851e121407e53778b8610fc1cd536786ba4d9a96fc4ad05664b7a9bacf95208641a4153828f090a2b329b3c1e90b964d9c9b9c2af261d4dc61ad856aa6df01942e492bca6db41848278f950902410c83482a7093247d23eac17d2385127636182cc89331264275849c8ad7120401e84db10122034431881b0faa216c1bc856b0d5d4d4603493508f1b1e343e2880ea6d71b0c264536986c60e3a9b3d2f707394d9627d84f509854d8e1818256a6c30bd412b535f8b021b4a9aec03d090203b41bc935b82324d663e9935790c21e0a9aac2b30d5d4d4e15781b8a67b0d8c026933ca6a34c1497b927b82ea49ea98ac2b1055e4c54835534f8faa1204431880909bd4d362f48600a69703b408c534982aa49fa9a3c0dd1e6116362c5858d00514d161ae82b725a24c3c97bd2f70fc94d0e0ae927ea6831f54431933f8ee2020a99ec42707194cee0708ec3006600bc8278f952673109c9965337884a105c2825335896e1412999c7590a094cc604a80cea65f0914067532d809203749438f30a657012405653298d661642993c05d26094c9615f82c3061d4c8e431882b0af54c860be81d490ab218442a531f8fca18bc40d884ca63b000c08c531b82ea016c93dc5c924f54c661ad803306f14c5e32b87070d1d4c562608fe4a4db087418746b1a4da1f52356c6b10ae21ab2989c03324b94c460ba85c9056e06e2987c1750b9606e2316c5e90c594c3612381b6a617091406a53098fca4bdc0db530784a6419a982c35d0b8e)) (q (ReplayFast.packedGroup 6 0x4dce2488390a6db16f42cc92ee812f025c11044e789ce3f8a833c7d11e5b46c42ee4f2999ba3ccc66e81451e323ca40498f2d1e5e172c83383b109520e743f392251e564d3e0f1881a9e5b0ec41ee8f331e6a3cb42df81e7260220d48e287d1028e3c32987c40124a54bf68fc87e2a5f3146438552f58b2a1772978c5ab07214b8e2e791d4a59f01943ba52c3a69e1f42937c5150929478603092cea0e74c3c983506b8a2e10a282fc5990371416e08180f89fdf165c2f14feb80724b8a670c5a306f1151e12381b681274d146708093008205142a3806f19ba3c6479a8f331e5e16f42548067073a4964419808f03b2179a7f0c4ad20e53aee7f384a71fdd151e9a28ce1012605140a385471e323c347958f351e523ccc9b98f2e982f12a49c8454783aa305c7ef90410a8e411260bcebb182e10dc82c90571f2640d40f58fe0982f305c7f5936d20693fae02f82af1fd64d4c0f590591f324b0c25490338fc64ae49a54feb855e4bc482c90571f263f8642c905b20d53aee7f38fe31f063fa47ee81eb0b7e4b0c3d892591fc220cc93592f51fd533860ea92fd19bb037c0ea493f82fa1744990802904fe03e23fcd26f208e079c8194549a5f20e722a3c4370952305a273c4a90956417a23ec7f90fad024e0a28ebb1d4647840ea8f3301263cd2156c5cb03c64e42049cf1919ba33849ba8f2f06ba019c25485bd127e0e743f087e3257247e426e85470a92051c7868f2b01da00d49a581150eae0ab426d809302b611f43cc84e6a6eb3c6403882cf075a3ce479482b709560b345ed4ec1871a0e2c2d784969d774d148f0814503aa3aec21b8ec08bcf179c2b385e49d77305c76080db1d7612a4762537383d60abc2548e64a6db12a481c5367906617729a9d04520de07ac81c53478922460a9a2c07123e54cf636c86d3068e4c9e2a181669d83036c76051e183aa4c9c03891e0a6770fd405053399ab2356c28251a1868a4682999c30305a14c9e0ea91f323c14c5e15782b11fdd4c568d89300a61f499c980530da602166401e8835238a0de282dd26b20b54c262de839aa60f018412385bf036d4c062cc85e08ff748943fd52fd9e660f4c79a52f1a48e4b9697b92b6a5c7100c92952e18dd6195c37452dfa512491a96ac5970bcd4b462d5838ca59f4b0c2e5824725114af615586dca3c3478482b83bd20dd4a263f39225036d49be0fe81e3207549262e881d2a477473400651e58bd2213a8f0c3d3077641621d6c5d7075903de8c780f6a2e31754944506980ce4b52830c05b24dd21ce1e292ce8f1316fc3c448698b2a41a23efc5bf0fbd218e2df91e08eab170c3aa47b780b61eda430c06926cd21660f5930090af05f48f248518df245c2425c36320c120be1e08862905b0d8c972482580d24d12411c35d25a1206e03493728f7705cc3dd48198dde48ea40bc6f32491056e0a6815a8e0b1bbc382418982e606220c7c173031d061e0b98186831b05cc0c6437586b60dd20acc14d02b1055e0a68156837705d40dd41b382ea06ca1cec35d073906de0ba81b6836b05d40da471d8de21c7238cc6f10e311c5e37887168e031bbc380439f86ba0e7a381c6ef0e051c6e378871a8fa30f3495e44258dbe10923ccc7d10f311fbe41288228f8b20943f747778f8a1dda1f8c81b07e11d7e40d875e901b206c40647e590361f923c5c81b0f151fb642887ec8ef721443bd475b90d21d6a177c86905dd1fae43487ea8f8321cc3e04813909621623fcc8570ff11d4e43087528af720bc2bd4811905a15ea273c81909cd1fa640b84e68f832044273475b9026139a1f8c7e907e10bbe3e082ee801b1d6c00647538ea600323afc75f00194b0e2e58069086e0e6a960c5cf074d4afe0319376a56f01a498742cf86ca0b3a955c3c3264d4a0e1b292b6a4ef05ec955524f8dee4a0a0c5c5a10315491e0349276a487053c923522d86ce48b2388c6f30e21490629a9240a46b07dc927522f86c648ba914c6f5246948361b1920c81f3054407c46638dee198a110c17f04411c8637a87208e4b1bd439247278dea1c9a0e9c17d03a507460be81d087f30d9c1fc41ad82f606b20d5c17b0355069e0bd81a6835305ec0d441cf82fa073a1c5c36307150e461b183908beb1be42fa470f8de61c3a386c6f30e191c2e379870a875b0d941d6428583020a120d2c17b0349059e0a781668e271bcc389438d86c60e321c4c3630711419603c9064a40f174c9a351cf8692490a05ac6f50169470e03e91cea32b0d8c903506d8a3e4652835d035209a16fc3d8506780c601a47945061883a0e3282ac30305fa0b22827c13b037a03421ccc5bd06ba4bc41cc504388da130a0eac353028a0752574cb150dd21d345744fe5823e00a2798c5d50ad51ec61e692288ad7195c36e41b98b7e05d48e881b884870a5c18741d586a61ec40378fe503aa019c82a85d723e23f940ea806720aa0d4c1ee904f20c20ec43d8805f1e62175c821806f02fa0234960930703a507561a987b100de07542b585d7075508f611e82f50485418e36186e6a06f0f748f84e6580ca05d49a592bb257d20f61e68e64875301c41b2849f07511ec61a98fe5206e01940ea90630b7e410c2b581eb076241849c1836520ce0d4a2b5d0611fca07541b2835320c6410c2b5903702ea16fc0f582af257e1ec43e2880f107a) (q (ReplayFast.packedGroup 6 0x40bc9a18f7e822b459408a907d0b364f9c8b485b9278a00d49668e9e822b4f9c9e280351d3e04547bf8057010604547bf8e33226a45a48b285b9278a1dbc964884510764c042f0910f0ad2164c9ba93e50872453208ac04b02f64f9c719913506ca45949e280351d3e025403b802901d649fc0aa91d301061dbc069935725fe127c0998115205d474e01a8e9f00b2016c81790ad0266474a97fc077006a3a7c06791d5048a175c97f53e79c6644d401a8e9f006200cc83e910f0b6619349f2c3db109538ce01a8e9f00ba45a48b285b9278a38cc015804d221e4f7e2cc92cda59a178297fd315215938ce01a8e9f00ba45a49e28e331efe4afc3f387e50eee20ec04192ff0c994d062cc93dea5ff45949e280351d3e00c4019802f20fa443c7ec85b3083a0e44977c49122ba20bc8b54e33812a00d474f8e330066443c056841d01ce4532719c0951c66443c977914d083a02b2977c0351d3e01748b491650b724f1421a92ff073538de2dc843525dd38ce01a8e9f00ba4f149a091650b3200d474f805d014645a42dc93c51c6638dc041876f24b20e6c1ce843b087a10d49ef53e38b4e0ddc92a83fb04464a629f0c3c322b94d1e02893469097013442553df86f20ddc2878469081e1fb43f452eb8b8a4baa9eec0351d3e03747bf53db893e47529ebc28d27ad4f662d38376a7af16940c653d581a649640db8479048a47fc81753d382120a929e8c3f30be94f3e13c82caa437486c16f53aba75603f29e1c48127854f360399268a79700d40708e9ea79312a48ae47a78f4e45aa9e3c5d703a54f1601a8e9f03fe45929e0c03501ce3a7a9dfc3bd0bc14ef68d983769fc301ac04a8fe0a75b00dc1139254a74f00f4145818ca74701941578782a6e316c40d5535d807e0edc0c69209255d4d3e13c834505954d2627484c6a65f15f48f85289864646728f1c12301f11ee601f85a70eea0a2c3ee876303191dd62408378806b051401a43a9851648d490d82e2806b459401a913500e20ea42db91f122ba00d489a93bd07620f7488785e7106a47149a443a9806a44d403883a90eea127c3dc91d321591ee624f87b926891dd68178775215a079c0a38fd92722437a3dcc3b1265d1dd601a9135205e0ea47bf805f22ba1dd41d883dd221e0d6c2cc808d0faa0aac9ae93ac8eeb00d48f19134806b40bc1d48f7f00be00d4784804122ba12a43dc9289215a01bc047916503b2080c2de83c120fa0e742cd8774a51312a402f824722ca172c1e081e725120e723dcc3b1205e12a47bf805f22ca16f41ce87e1238a1ee48a683e1221e4d263e893ac8f73037c7bf43a9806a3c24020902f22ba01ac1d4808f07621ee48568065269244d425485cb073a1f9c912934f21bd4d261d883dd221e45940f393708f7301ac01a8f0900820ea404a817d0f7244d41b285d70faa00a40e9834525db09fc16547b980d60ea47979169006a3c24020808f076240bc8ae80670952170c1ce87e51076459403593bd260219349da910e8eeb4bb495743a9a2ba00d478483a921bd152625483bb07390ea681783a90a921ee490091650eea41f22a4d07d03b21524155916520fa0764035859b040e3cdc8b485b90bbe20d49008775a46a4eb22a4c2df05164eb21d4c1d9012a01ac10190df215a459403285bf0eea0abc3d680d3257220cc926910f242603ac9a48112806b40bc8ae80d91efe15249e081d92746443c023814721be3f640768035277e0ea483e828b030e1e848e680fd08f6120c9b485af22d50ea60a38fd921be076410190ad22ca16fc9d39391075244d29dfc04703b2088c113826520fa080c93b90ad22ca0a1c2df924aa7474f040ec8039277e4f14113907d04064e8c86f53c583b2051c86f8fd909024f0c83e8203274742b49d19164a787169c92a91bd06f14f0603580a3011e011c022910f20fa08f411393bf155607bc86f53bf879a45922a4c0d91efe01ac817915d011a15229dec1fd21bd15261d880e5229a0f7c9da8147226a443c8b28fd900ce12a401c85bd0a9220f29ddd32103a606ac8c581a8a77316cc0d553b785fa08fa9dac04707c2023a9d9c5b303514ec623c84a91017202c3f1532f87ba4cba9d7c045034948ee01e835b01da48ec9c053ad828e3f629d5d1cd0f414ea616682af15b94e9e2e58145028e437c8178c171fb14e8e03282af20bd4dc62df9301106a20cc8e280d322ba1f447ec814321be4b3c817532fa21e45749978f7f00c216fc86f905f0f620abc7ec8143205d41ce2df9072a65f07ac86f53158b7e07b40db443380b607b442f442d885a13b421952df8952171c1599370a4a7172c0348249086a4b7a7f0c5cb00d2034c99781b69e7318643264f3784a63cce2e891de9e5f094c9244ebb9d7612a47f04f29a62a3faa78cc6dd1e1b11dc32f80f899bb16f441a8833238a4964929844d0735024e794806f19ba024c8e98f2e8127337479480930762023479993a31e6e170c0a28f1900ce12a423c87e3257201bc0a38f0d1e564d2c15582b32642175479c53a5a5fa496a9d1cf33011a01bc1d885d126420aac0a381451e1a3c6403384a926964ae43f184790b7a3cd223cc06708f14e8640e854e9fbf12a47ef539f867e0d629cec54f0eb6207a9cdc27905414e662ea81d2a7270a049275383843a16429bbc6df0c8216d29bac24b0c5d) (ReplayFast.packedGroup 6 0x1504361813b098d17660e085d88f6b1ed43e5546b8df251a62f88504a8cf05fc0be825686ff117c1bf83ea827304cc09c80288aa7117c30a851f08da0deca2a84930aa648f2a32c46d0929518e14f9440a8c3086c12e545f8c1e180c2c8545d8cee1a242c8545b8b1215f434a54598c2a10c2a2bc0c108a6056c3c784e0a8ab0e841f1545389f613d4263545182b61e3c2a7544fa1e23a441dc9114a89b0f2c1e48e9ca89743dc74283d7221951260de825aa88f01bc13054458bde0fe2a21c077099951062d881ac84bf1aec29f872484b7097c17e825aa87f1854214543d837a0b32a1dc739286f18e4a1b542d8d9e50b2a1cc1bd20ab415412c5437869a1c9a43bc8770e31509628c942483a317540e8543588ea03e2a19c043011d50c619091c6a85f13ac263542d825e0b2aa15c33d0a6e1c6aa14c53f2451509e2d681a8a84b1d248e351e9816e47a20d3c5ad034d508e35e8724a843069c2d885ad0e25507e2ff85130e0920662898818a83b1ccc31c8698881f0fbc20747418e82506e33f870ea833072494f54178c26181c2c8541586661c62a09c3190cd61c029f7c32727dd504610a834d04b9503e13c82a4a81b13d4217540b8b564da2a04c4fb085d4a3e947871888170fbc20554078212125aa02c7b50f254fbe28c93eea80716bc1c654018ba207429ffc639069a096403a825ca7f721c438d53f788e203e29f7c74527094f8e11c93e18b5a06aa9eec19127aa1c1c11d53d583220a8a9e4c46d09894f161f78444a78301d401453ad810a083a9c2c617238d4bfe43687ef0a9546068c08444a5f70cf438c917702b54bbe2e983a6a4d314cc1f7920ea4cb18a438d520f8e361fd422251bd860608ea8b6c2fd047545ae8ca8ee2a2cb0d0412e515d8d4e1c62402c80510f544d62e98f948f8b1f14436510f8b62069a86fc3f90a0942b624b849320fb0144968504f809e0692817c10f0d360b2a7ecc1bd04ad3c262ff8f0a9d3f01ec8f94e398ef61e5271ac05b0786172c0419265073933862d393ac8ee7120401e91b906f1179602281a887574f5c146921a84ab00fc9eb91bd24b90596024810c822b172c0db40f18d2a1a3c13c8772806b05949ee8115006a3a7c078805500b2016c02e902f215a44d42e882532386413c8ea40f184aa44d48b281150b9e4f7403b83ab006a3a7c0788fd9005e437c964883b27dd03c612a9135022a4f74834803501e245b41f540f1806a3a7c71a8e39022a4f74670907d009e01dc078916a84ab338483e9165006a3a7c1c985e5005600cc017802d221e3f6478485b304aa45749b493ab083a0fa212ad1650b7a00d474f83c50bca00b47848255048a4f7404a883b019e01cc9fd902ea2bb4f149774255a7ba00d474f85e5005a3c2404a8033221e0d8c0178fd9005645941e285bd19c241f40bd93c5022a09541ce87e30fce4ae49128777262a42b403a8f3700520aac07792dd205d095601a8e9f0bca00b4784802f1fb200cc887802b19c241f49ee81151c7238d40788073279240ba078c0950b660d8c0bd802901e203fc0d68233045e0c3c12a80ce9e6f01d479b514d82ba01cc9c2813e8bcb00d474f9165078a437c964883b22ca00d474f83c50b7a179286fd3c5006a020c74f4ce182ca4f7401a818319c201d41044ce1806a3a7c8b58035030605949ee8115012a082412980ce82cb04549ee90df20d2338401a8e9f02ca41f40188f2f215a016c9e293c1229a0f6c8b2910f22ba1ac47ec920f048a4c543d480e1238a4804784804927c5483e9ee90df00ee00d474f80cf012a45ae0708f08a1bf457489a811527ba338401a8e9f02ca41f40188f2f215a016c9e292fb022a4f7479790ad0b96338401a8e9f00b64f149ea4ce1a7ba045401a8e9f07623384834c0772551059608a80351d3e41a40b283b1255233869f0913482cb33847ec93ed22d600d474f811527ba3cbc8568165226a41a495491650b2e16fc2e791d5093e4f148ae85e3106a20e48e291f92626443c1ed914d0dce2c2422984dc8d6300bc42f86b11079338608a93dd006a3a7c79790ad00b64f148b292ff10bd1e9e2428ce082cb459408a93dd1e5e42b42e59069006a3a7c02d93c51c7238d486f93f727fe3f64017808320c21dc43b792c9048a4714069925910761e9c95b839d0556127c7f7916b24d200849078165027d49a693493dca41f004404d920f03554ffe83493c527ba00d474f93ed01de45ac2cb8873006600b48878f09012a484a9fec03310e54fe63b487e8a0d304549ee8f2f215a01dc89a85cb006a3a7c02d93c500e640bc8b283c527f61ebc0db824501a205549fc8003279241a29fcc0351d3e0f142e5805b278a020c3b7925927f14fee3f293f988f245729fbc11527ba3cbc856902f006a3a7c86f886122b93cbe03a8f2ea7eb16fc92641878516061a8b4c5b322d14fce2d9805327754fc60e9918b26414fbe01a8e9f03fe179a3d3c5930b6616c43d3910ea7db013c2d8829f03554fae40084aea7d301341c553e7897e47529e5c59b27594eae2d9805307214dd604c922ca5ff4b2441d85e6a2db19148b652cd8b1e15fc34a51d38b3616e490593ac8bcb4f142f24115822a4f2c784516980a64da27bfd1b106ed38ce00883f8822b459401a8e9f022a0f648ae4569a756063208ac0351d3e045402a805900ae)))) (q (q (ReplayFast.packedGroup 6 0x1cac3874cbb997646bca4280df193d52160728cbaa907089c6aa54818b7a0ef4794547f82f601140144cbb997603648d78cf29aef089c6bb54638cde198a9e5c12f0291035606a8cc301c232226ecc1fb1b591f3e3e781b69937190c0654b57809e518a06ac0cb01aa190c5ab40d581aa2d5e5ab8c9b19020f4c6424c9b87b20f5c6fb40d596ae0ec46ec8c9b07b20f1465f93cb01aa51f606c8cf6a79707fc28184f909e213fc99c8ded0b364f2c2dc91eda40220d42ef4c9b9936032a6eccb570196326c0a981512426032c1e886471bb1035618482ff02a6053c06a91ed25052d5ea3e8b5701c232fa64dc647193551f65ab8c84a3a701a43c44c9583e64f2a5abc0cb02a2054c64a8b5718ba31e49098c6d03e6474c9fecc910c82326a670c05d073932566708c9501c232ba670cc75192b16640a881fd27fa178c3d88835238a48045ab8c5d18ca00e4670837924ba31b423d8c95009e0a7c08653fd83fa4ff4a3dc8350bcd4ff62df85bd03fa05440a991c524021f445ab8c5d18fa31c46328ce102fa31b4027836500514c2e2f692709b2b0d8c1b283e69adf12a44a04ca788360e3248bc05d111307d4041483d83d2020a2c6c15102a616323edc5870c450ffe1588ac683170ed470840cb8196331c06c8183a35e33fa065c18305ee0c2411f850309e2032c5ab87db107a011c21883ff111224746e28ca707be062a1ffc4f1008e140c21887db04560ffc023891d122e3712653c0e51b81245e954818b9b7a37242d081f30b7a0f04905818a907b060c5ab87db235e036463047db805631740238045008632cc48b8ca71942330c0f987bb0f461f6c41e8cbe9a9b0edc9574b5781c251f2556c153029e249612980d49087210c3ed8376923b2474029804718d9247663c80451aa9032e18482ff019646bc12e48d38a565142065c8d3123a054c0a780d9124a032c630492581c2234e48e82f7061208fc0c188d3124a245c62e8ca70b4200ac0f89255240220d466185b90bc20f6465f491d85ee0c2411f818311a6249448b891d194e2ab40f98cc2955b244464f824b01122a8a48ec4f10a06060c023843105ee0c2411f88d3124a245c0a9814f123a2ab40c5879f10824e1c06c80cb19d52ab60238153029e35542048b270496032c66f491d808e07645568d5508122c9c124891d1a992ab602381f3155a10246e44aad84ce2c9a492c9170a0613c46658d6f124a2d5c6488047086237442048aad03e6388a5abc0e11995249666580e101123242469c4f10a06054c0a892130862060c17b8309047e234a48ecb2709f20bfc0e985d50e522d5c3148b5291a701140a98151242651fc44480e118f1233e1ec8dc4911308ac1ffc4091351060e17b8309047e05440a983ff119e05ec0c188890052234c48e822b27fa5214661491d86120bfc6638e2d291e09646c882491125234e17b8309047e233c0a9815102f6223401448cf87fe0bdc184823f02a20bfc0a988cf11a609640be8029122e2232469c91702a6053ca4188d31c5a092c0658cfe91a7520c0a9814f01aa05440a9891502fa00a41b188d2922f245ca408cc6919f0ffc17b8309047e140c0a882ff09e2054c2188363005205f412c8911122a520c48b88cf198d245e113822b1ad5245648a824b048e365248ac50309f213c427f8ce30492340a488c153029e0352467ccab193e329c1238229290522260a88153119d0ffe1ff82f7061208fca43850302a213c40a98889045208ac653817b242600a42188365196e24544888cbb12a210dca3d49158456054c0a88229194e484c2788503086232ac18482ff235e095c64f8915048e17fc48e491599560c2417b82ff09e2095c64f82470c8a471c49248cf835205ec2c1802891130bdc184823f290e0ffc44484f10a0610c48d788ce92270cc41aa4911922210142008cb2922332ec2048dc0919f0c240a882ff02a6053c12b948311a600a448a88cf26162442469c14f122e244c469930b818a33ac2048c9e91130bdc184823f02a2054c1b188890051316e62d81f303ce353262dcd6703b636321ffc15102a6331c1ff802902f635ac11382f7061208fc44443ff85ee0c2411f94871b22331c3128153029e0d8c1b28dcd1bd200e42e5806907fe35ac11385a703b6495462d879a87ff160c0d483ff1c3d316e069854726150ffe0ec8d9106ca37a403485cb06c6373401c8c5b0612052c17f83b70b3252343ed87e506f20ddc7f5839b073a143c1ff84690a5a1d6c3f98445016e091c12b8892a91b01a42e58153029e1ebc983930b836e4c2c67f548782a2054c0be80290b06521c663948d1ad606a4a47c20301c23232a46c2271119521e278850306c610c41b293fd045216844899487196632dc01f8cc30b7a0edca45c1f32913482c3dd548786c610242028dc106c619146ec53fd8b060d941b193fd045622329feccb3196e329c2cf81a903b2080c62e93fd198552166658cc70b2a0bdc184823f02a20bfc0a98cab04b20924a418229194e05ec909802919660d9465b8069076e1e22a41c15102a6242c4848028a90308a4653547f808a3174a3ec153029e03740668c9ea8f746bc64f54798386083240bc51d064a205a405c4a710164c12a3bc5d700fa4fcaa3ac1bf03824752a39c1bd041951c60848148a8df18143088590a8db16ac2d484928f97) (ReplayFast.packedGroup 6 0x39c05681650156245411182370fba10f41a9491587f6246c64640578086062c007891501620fec02b91c51236039c64649158096003c0c5822300ae48043dd80dd1229015e99f8153029e017402d80571b062494677443d8ec61eea0a5c2ad0086140c27c84f109fe03740738cb30296340c7018165001e46ba0a5c5bd0316010c0a58c8d250a02c4015804d0096088c6aa859b2911052e2de805d0146062c0a5814f006635842cc88351066471492c837707360e741fd843d08764a149a0800f24fe3142659c18b008637b46ee842102ca339c058802b009636f41118d591ac248243dd4c9fa50a323621084271b8131b61fd891b8b320dda3e7c64300851dd61ed86b1883646520c5c04303b2062c3ba858d01aa327c03a86b08eeb07fc0f88d668317062c0ec82ad191216340f98c6c8d6307fc06e8cfa8b4b07fc6ec458d809616b411b81a88317062c2c2c00f008203520c5c5851b5a07640c581e31b1916160ec818b03fa079c6bd418b82a2054c0be806f290e00a406a836502ca060e1f1808e82cb108494240e382a2054c2c240cb9b0e079c6fd40438b4a35ac70f804303ee36c2021c18b01c637fc0658c8d07be37a470f858d1b9a16946b585a707624e5c0c580e31bfe032c64683df1bd2387c708858d1b9a16946b585a7007e0ec40a883790eea11ec6908043021a0a1c9ae40cb83160204065858d07cd032e2c68dcd0b4a35ac01f818b0762387c0fc80cb0106060c69085a51ad6062c70f81f90b1a37342d3803f076205443b891c524020de40c6847b050e04340b28cb28197060c690836500aa016c6c88cc70092032a0c1c5a51ad6062c70f81f91c2216346e683b10d62015402b81828b4b1694007804b019516960718dff0316054c22f80ad055915a62d282910ad1062e0c58dcd0b1b038c6ff8ce70559062e2c6818b00ea01bc67f80dd1919062e2c6818b191a00cc48d8d91191a37a43e78e109237062c646858d00ee33623e7c1e5123635040398cd8831736440c5858d061213e417f84ff00d601c40368cff04ae37a46a08e11098a091c2548b968317062c64683cf1c21062e2c68071031637a22c6c0cb1c3e038c6ff8ce71b9a166465d8de9255238b42c6802b0082012c6468d6b07a207e43e7837707f6344a3e7c0e31bfe339c6e691c5106a35822c6ce1f01c637fc65d8de9255238b42dc836519ce37342cc815102a616340558cc700524a0c1118d9102f633fc6b58061049a00fc0f087ce99cf013420e92849977387c0718dff1a2610746e683b707260c2417b84f909fe054c6738c8d008202ac7088145047635042628d6f1975344e18482f702a602b4058804b047534361dc839a99cf46bc66cc0dd19fd332e020808e998f05440a9817d00fa00a23e7c7cf24a9038e66580e3198e112418482f70476140c2788153016202ac02684289997038c66384490a06054427881530096332c66c80df19fd336603580e71919332e90984292509038e66580e31919332e06d8cff014601ac0654cbb82a2054ca3f4cb3801e032a657c53702b532ae2ca81ed0bc1329e2ee91b11fd5233e1e888ce994b01f49e34ca1829e05c264fc1e503fe3632634c35102e1317616381e3055e2ada62dc41b047d2236321825c90c31aec26142ad855a218406c80dd18b9218615680d5111a317464f807700ea01cc65b8cab194a32bc65f83c310c1246e2548e34911b0ab40708c61055a038464280e1055a035403b8c7d00ea01cc27c84ff098a03841568c69095231c417f830518ea0b1c15789f0855b0354036806f00e201ac48d888d18b612a40a38ca101b2339c67182ad19ad32866578cab055a328264dc5cb2721316e64d8cb69237329406c8cd8911b51f465f41d394ee030c54840d59976035444680cb123a02340e94915a35e337a488c4c72689223606580d5197624740e980891119223e488888f076e0f346f049119b7a37241e08dc4911f52446f245858b061614014488d98b6054c0a8888f0052032c06a8cbb123a074c48d86430c8e24441018d771119244618482ff04b2244448a88929237316c0a98151111e00a41b280cb01aa32ec48e81d306120bdc17f8239040632cc48d8dbd1afe190c12c8dd1122209246538cea9967190c1b28de51b1a0c2417f82591c4624441248cfb194f10fc490491b86ca0c2417f864304b2244448a891b076e326e06c8cee98b7054c0a8888f00520d9406580d5197624740e981d9196e247465986431996170c66183b70b3217844199259197e11e40a28ca4911f032c65d830905fe05f4321825912222454447491d8b56011c1f08ca683a7074c0bd817d18b6220a0e9cd1305ee0c2406a8c9b008a08e40e9891d0086343465082271305343627f84f10086125402289832906089c65f83cd0902022c57a491d8086011404084f109fe24746868d63092a12044c94d1381aa326c02281d303fa07cc6a84c9b83a603540a881530052221c0fe836509f213c427f8147028a125468984c51a62367c6d18da9090212a44ae41d383a6326c65d5491876a38320e9ccc3292246bc711830905fe097467d824b1c46330c06a830905ee24449e381d319f637942c6843f008a08e46b382271651524618482ff04b2244406c8cfaa91f16f49805483a90632caa46c12f0d860b2aa43c15102a60d8c0238028a90b)) (q (ReplayFast.packedGroup 6 0x9e431c834d0dea08548c3941127fe46ba37fc5f70dfd103e28985ff081d5336242930ca9971ccc67d86b90c721a646cf834d042a5044a5593ff24fe4642a64c32306060a4c11c485783ae215c03a8ce69e6f3cdc42b807902cd531e18182f506124e0aa62c30305ea0a8aa61c0c7005153060cc94bf811a083aa5ec0ff005152ee13e8662a97309f415182a5009e06a2a5bc51314450e3e35d838ea96b085419191ab04ba4a2411d817d012a01d46898191033a4eec8c3858b296709ec01454b18d061b8a5c5c51b06f64e342494b4b969609945c554af813a025421553f58d9a4fd2a56d1d507d152ae12c94a104b952a602683eaa707467c9c1830ea94f09a41378b2ca94b012c95354a380ee0f9aa50c07526412bae5c5826715d5527e13e830ea93b0d8c1b283e2a93702fc0ad54998b0215f436c549790821e7aa4ac30f233e08642c8549380f2215aa48c269176152260268390a90709c41348ac0a8ff19742c8547d80d6339aa2cc3eb07c601c48ea545780de073aa16c37b0851509604d8220a83f030429a815aa827064498354078a860d3c39453fd8c7a16429fac6c70b214fce0de93d9811a0832207c0a5089a103a9eac21927a146161969184a78f1dac1aa53c38c764f429e0c6390c954efe1a3830ea76706446ac82a0a74f04442988158a72f0dec9c4538d89f610a29c4c10909314dce97d864aa6db09e409382caa6bb0df42da53418b224cfc0e582c8a67f1adc36085909c6b38d417d8da8a6530234993c191041d4c56191819f260f085411d52fb8c6618dc2c84cdd8766337296fc6f12719360e1a08d82991b00ec6464c7987b231e23e7c5cb0f9d1e261018788995716fc65552cb8a4e515a41ec05b1079245e1e189169c6f0ef471b52c38b4e4d7293cc5bd277d49de1da92de9e530f247945073879241ca919c3cd258522361e6888ca3a30edc9b651978b724bd2686c05d1a1945761a4942ca0bf147ca2c4fd98a6e4bea796c1eb27e938d619193d488670f6421941878076061a2a4c0670a91151e030854687e30d7c1f84dd98a6e37626e4c3371b91358e1928d6298e301c46384e2d807e4f6208ac0690229388e28894129c3f0f3c98947a7807a1e9a708c31b283d382e0f393069047019c4114e03887e170c125938899c716b46714c618b5e3182663c365198d37fe02993b29bdb0c84a1243ad80fa0eb26f4c05324ed37961a6863d038246aa6f0d19524d608e26eec1c300d608226ecc33d0e31374619281090d160a926e6c1bd253d3726297915c9b831adc360946e9b7b145c23085649b6314dc8bc887102b20acc38c4dad8a52153a6d4cda30b221bdc13e91869b47070431b91aa9b3f18e46c8c733016936366608cbf0a09361e91981589b07465c1ac4d7f8a9e35ee91387189aef0d147ec4d6f8a860d3c3924d6b8d0a501a6b3c127068e0b1a6b1c67f0e19356618182f31aab064411d4d5184b2097404a93c09a830c8c0c891bd27a934c62538f229a431aec3724d0380ea4a5a67fc6210e2133ee1a686390e4533de29a87250e420cac312918102b533ce35c932899df0d3c2a180b50e4a18d49944ceb8db6382a673c34f264d338e02582370359108e20a84230a09337e2d4930a99b300cc2cc8872996705841a680d0992300c42cd8872991b120c14880fc98fb016c98a4c798b323cb49894c7187be332a632c5ad046a06a2630c05126e524862ea9320911b07ac82f47cf88f24bdc9d1478980de17549f94755958609a4576414b82a2054c0a54585801e47c20c5d1d1036d059615781b880af19f4387404380ae16140218c81191a037c63040438086323418482ff111a1d540be816500ae16146468c61190a0ab40c5804319121f3c648824b0b721e2463e8365198e32cc0248c790f6231923c4c15102a60e4c1e0843f12422e4c014804d07cd1d5602b8585191a3184642818b008631c4030878918fa32241e087550c8632423c4cc71055a32cc3218c79192232242cc83cd0f1105961568043001e0592646c2ad008646bc007816500ae16148d7807718fa321403a8c710316010c64083bb24a64ff22c2c2ad0b0a323266bc145098d32366468042997701a43aa4c9f807e169c92a4c8d82a602ac628c61901592ab603a927e924b039c65d48cf803e49e21a9c0b325961e8a059c5a7274d015e02182ad00ae0ec493588cf0165052e0bd804b0051015e02b80b3855a053c059800f01ba49fc67d40b38086039c0b28dfa80af0ab4040804302a6015c1b280e7124a00ac0198031198e32340a580b3196608dc1a9492581ce0ab44928c9f155a0ab402b80e7124a327c1b28c51198e013466b4c51855a015c0738925193e010c0a8815319ae484c65981d51c06361c2cd8c5099af46bc06e8cea996716ac9f24c9f808632340079284924b039c02b82ad00862494007807702ca32ea492c0e7124a2ab63e791af197524965568599235e0374671892518a3016c3c44aad81ce015c1b282ad198e012c556807d01020c2417f91af18a12ab61b28cc70096012403e8aad193e32cc65dc0dd19e532ce0c58043084202c411180dd19be4f0c67b4c9f81ba335a628c25d041e3292492c50309f213c427f91af1a0524562cc843d8b7e17820a5cd55041a163202bc2ad0296015c015803301ce327c02140578102062c021815300ae) (q (ReplayFast.packedGroup 6 0x1140a455a18d021baaacfc32d06a922ee19e88baa74f0cd49d3559d8c4a52aaa02c05327710aee0888531057650140ac559b86820d62accc6810b21565e11f823b00964dc2ac9c7f92b2656560f981f11cf5564e0f787f8ab23012c02482a0a7fb1cb4437463b8c764ff2ac7d27f00ee01ac1f2558d9ed23bc406b8e8eab170a9402782a2ab13009400b80aaab0f14dc19e8158ab0b0c94345851d0e2536c619e8db0ab07051cabe4caf867a32baac0c3870216475aabfc51b086213ec24d557daace0114150557b876238b2abcc3a107d155de31280b704b555d62c785870db155ce236957186f6475a0d1c1a3054d55be3028464aadb4f1c38d556b82fe05f412c55698a7e1ca2556c25d155a0962a33c0cd28cd559e15094a703515596035927eaac7070412d55618d4e1c72a99c2790d0619cc9a0526d8df249b215ac46d0a360dec249421190e254cc3788335029a45e44388caf056a02dc3df821104b904deaa5825a826304dc0988028a9e7556c03c82568dff53cc37f555f84f25422aaec335283d0ad619b85371bb20ad40ac549f8dee527aa79c31d29e60d041ac874d148d556e12e82572ab317449905485864a19fca4252118a364842aabc657234e1a3a402c805095d555623a850496cf0d1c5b3502f8a6e0cf48bc8871205d508e1a49422a94f0a842d882a4a77f09e49df4b4ba94e2d2aaa9c87b0e39554628f86150e25542e082950aa9e753cc4d8826513911a9613c86a4aa9f150409d8166aa9b174c36a554b8baa1b52a83c3432a0d5096a12830eaa9346942644c378c6230daaa3c4e90929551627e84ef0929550e30b93069b0f11a42988d86a41f14cc907418fa92e063aaa0c841106d54fe035806f04ad50660959418a9070c0c14a823a95d7520c575516da2da0d62a9ec3912756013411c553b86821d1c1ac553986460674a8f55298e620d62a7dc69b021e53eaa81c7470c2e192aa79d4f32a520d04a814921899201bc490553783f607fc0f29086aa671894a154f1b9e760acc78d5529a9e60bec191952903220a840a3820ea97711cc35a8673297553cea9986fe98eb0cf429b94f3285516962d28c8903fa31d2a99d533148d54d61db8e86a6cf0cf49b35533864654c63a68358aa5f09e4163547d80da51f2a96c3e708c9314662882388dff1bfc502552b98ee07f46455529932e099c4e4552782d20342a92c531067a372408894f2aa470a4c18755218cca1b9aa8fc04104714d9e10a8257235602dc3129367195d54761a09506aa3701bc9cc551984ba095c2e8951580de4c82a83c73b06b154160a382a0a96b0ec42f153dd841e081c9d6c06f252d3cce0378f328dff0d4437f5367a2ee50aa98ac6bd1add35663099314989f0d2c31c8f3729552d9e36186a582760b2a34fc69f0d4a20a49b341d183a2470c0e780790991215e2a1834f10ad2c66289895f862a1c02491c6cf0e511bfe4af86ff04de2d94482c67f12071cfc37546ff84e2257c19286f30dfe185c4918cff0e1a541ca8286770d12241448192fb2a0652d2491c271124654144cb49238c2e09a41928b1903222d9ca8a823b05424f7405480a702fe03fc49193ad00512c66a898b1896cf185c6ac495f8dfe257c5b34c378c0a4f425d9c68512c30424153495f976608541918c4f0dfe25844af8c369c6b173436e4c3784e22c6c61b819129ca083c8c883fb0476070404492850c0e184ca0b86731c69545e34d86250e3954560c8823c989f1bfc62755138e7e185c6b155118d0606641534bb38dfe2eca677c0b50c6233baa87c345029e049c6b3830f049e339a9eec215064a4f72a86d18f2461542e0cb82a69e6f0d3431e82590baa501a42bc8571e6e501aa84c1bd1acd2ece1348bb29aab02342324b6784de2d9a61bc323186e2c6c30c8d54aa0f09a4a4194a717660c8c3889505864a064430b928b1ab2041415047118c2a1c4258cc271163149962999264aa070d2c0b85501827e0522a7fc331283d4f1e9e3887ca9fb04b41d184c8a9f73764a79d17702b140be6ec902f02b11bfe37f826f136153c68b494df89d613ec21854d582ba0522a65c34b248552de084827b29d150360a28ce702e106060c094b2a3d308541a6863919f652ac2ea91aa90df18e405a46ff8dfe53c4138886e9b530ccca79486f864621bc13c8997032206f46e682a10286081245dd42b23d232ba437c333042a0c8c18a8997032208ec2fb86190c0e184c02194b70e062194437876b13e60d5445f88bb1b6236a41a5897aa35f13a4a0646ff949653c413891af0dfe0cb44f946ff8c720d348d5817d2996085419183150dfe21bc3b5835529be064411d85f70c0e184c02188bf1b511bfe37f94d4a9f3186494346ff8c720d348d594110dea08540a79407230e1754a5586ff2322356430c92daa9ef1be410c830ea9eb0c8c0cf86830545526e29b949aa9e721944378db1278d3f960928fe4a9e309a44e454ef80d6023a37fc32303221bfaa76c6830dd553ae3998698a9d3047c9fb54e788ca193a37fc2a1054e356433286fea9cb064410354e38672056aa70c15104f6461aa61c6830dcd1f1606494c2881f20643e2840ea9bf2c6416b8be8a9bb117c79c54db833a4a1aa6cc14507cd535e34782a4a9ab18e410a941127fe49fc8c88996a9a70dec21654d1854e533e6ff8498a35f) (ReplayFast.packedGroup 6 0x5ac619087470e2158363a1960cad5f0d3439156ad8e7e56e2304c60927a15aae30d86870e2546060629180992307e464849178062245a839c1e720e55876193961ca5371b7c94d54e9820253a29e1c21d2785499619d9264ad530c2402185f705ee08fa6a8d56b1aa14ea608793a8ad4f28842678a1e96df0cdc5b756a583e6076c84d55df82a2577a9fdc52927f6153ab51ca5b2ca65a8674083c91d2d5a7e151969da68e0a827bad63f1e7e09247ba54cf86361c0260fc12f26d525760848685299e2eca4a0c941184a133c60f494189a61354623493d92ba2504267893c92bb134c26a895ca3c703fc8f1569b8a5214ac2928a9cad3316bc1c8562f817e58baa71c0bf29c55a5e06e80d901be391a721c0e701ca390ab4ac019001e02aab26d64d0aa15a4e2eb8590ad23056c06f8550ad0f5a1c72d80e11d5952262139488ad1f4194261568d843e17d2b20d6412d16039c72d568bac823da2b44ca5b2ccf3a04b338e96ad0f036406e8e48ad0b13ec2768496acff59ecb3f85292c87590c43d56839af615429fdd3fb10395a061328b4eacff59ecb3ec529282959ee1348b3184de2cc2b3cc2fb05e20a8ab34c17b2cd1536e191823b29b608fab3bc33325bd59d62868a18ace7470c106567188ae116450651bd815a06748de9590a0b711c482d566f88e204fa927c27d249d59b61e890eea77f053c9df566b8c2e5612a95d52b03f607fc6d74a5b94b643e41dc9120acd305fc11d5667876e3a2252dc3c507a2438a529ca5b04e2294ab32c5ad0c45478e23a91e2964f09a4593562dac5a2694134899eac5b09bc13289bcaa6f04bca974ef58452089c77a528f88b258b273cce7903f607f474b4e799cf207fc86742bda51e0af2a41d1c10e0139ee2858509143d391672280e51ced23ae191948291cf239c13788ea9ce70c94a2e87129aff14a46bf4e6daa6e39cc0f381fd1cd939cea9b8e7303c639eab31c52b0eda055a82dc27b20b559862d685e4a3c709ec8f147db8afa1f6ab2fc0470719597634682a2acb714342858a26a49f19e4927565985f6493ab2bc5ab0c9952561919494acab14342848a3aa97b0124a5e5653a22644ec1e28e8eaca316ac1c454898b565222540ca851502298ab27c071008a023ab26c78f02b1592e05289729ce30114a774e67ac96399c0f081f91ce1399e73381ed2071592e8378e9703be427ab24c5af0d1d29a65338a68ac5758ac604564782521312b22c07300ea54ba529c26f14a52a3e286850b151d30e6286850b18712e261328b88964b2a8c59254b3a33e52cc18756438fde1542b20c0dd01be3a3a534ca6904ca29ca592cb2504ce09945544b25964a09b455c563f8496091c851563d8b1215f4347563b80e601ac0a4563983220812533c26f04d2299ab1bc52b066258d62a8878f02b5296e52d826d14d158ce0f38114ac63300c26a8bf295030b5c540562f8672234ab16c45715e130ce286850b0a1230cab15c4cf18055146295833128a158a6152865729af529ca6b4aa384de09a41388aa2ac4f149425756258036003c08655998ce25662adcc51d2b713c960a78f2502cd04ae09581c905990d4e0198352ac47020c3ce9254ac4316b40d655b79bd206b42d684289e4b03d418742c19e820abc79240f5858203d2a3fc0112b6d463e008800f01993cee8c7947f0a093cae79d8f2b03c23d3ab0fc285061d587630e867b0e1903d607a9618ac37065c0448204ac33197c14242bb84ea0cd415d54fb8a66030ca7d56178a3a124ab0ac5a90d2d584e09095b2ac231a149e952bba57606eaab0c3372ac1217642e932aa9370ceca4d560f8a824b9aad4c3452b51069e88781a70e19573e190833f2b9d58361908056ac1712ac0ac483182ea20c40da4851a8d62142b04c3150e0557a635a95e8ac0f11cc28256058d6a1afca0b55e98d7e51ba433c5d310cd2fae19a833d17d553ee314844499ff162497947b5868a06f419e85371b9a53ec164432d864e33fa15cc275065a567c3da82b8a8cf064caf4401d80460074a335603864e0c3ab00c195047957fe2d78694abfb065410355fb8b5e03c2afcd06d0c421c7c36593d5247957de04e83f8abeb008400d80ceabe71aec97355f1863e0d62af7c65b0d2157b62d48430abd71b3c97355e9815208e2af3c3270c42565c8364be98c2e565c3864bd7981a2f5c5f455e585020b229b3c1bd068a4d9aaf1c1bd068a46aaab6c3332ad915ae374856b0dd557867b780dd1d29577e37b8283061d22ee8bc8871117555862979560823756947ec41178236001c08b55dd824e147c0a7854108da4b9c368850507e648f2aedc67d20d957660c98089041d575e3339322aa83550430055d582f605f410355d3832a1a5aae8c6c30dd1573e3a1835880af147402b444587de113422255cd832602a411e55cb808202b2ac4c6150e152f5e1698bd6a0bf0d8c1b3958920bd57262118492ab7f147cadf55ad840e56b410655c78cfa1b92ae2c12719cd570e05b8fd8ab83195c36a55bf8c3656f633d870a92470d2449155bb8cfa1baaadcc67d0e1556de00780ceaa9f0d1caa755b59aee0c0c6e653158e664c52ad9c27f1b9956c6238846f050956be05b8d76ab5b0114a2055ab8392095aad4d17910e240bc18188baab4f1b0c097849d194a1322ad2c69b0dd1534e22f94d2ab47))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c2e29391093e0b3a5edce0f09ee13f4715856316f6131c2698b788d5f1be437a8eca8b9337f467e8e2508722dd20d9c2030d5e07642e480d31b5e363c0d98b95828a34fa0d9c6f90dea01949d182af25d616dc0d98ee31c491abe2e480d30406076437c83010dea0c1c2f38835238a051416386af0b7e382c5ca86f709ee1bd427e8d3319b634f40358bdb1a923bb469c84c500d21b7497585cd1a893bb637c8501061a13dc277817b06ca174c43388310b5a16c469a8d431a8e204c69d83df25052f6e69e84f709fa1a6c1589351098e06d469c824925c635125cac06527464b640db92eb1b6a36e41228b948d5f080c0a285c924b234bc3578ec71b0a11e46c546af828a080c6978d7d060e0c0416381d90b92179c41c91f910aa13dc27e86af0ba6366c6c584c709560acc0468bda8d5f3bbc1b286f90dee05ec41885911b0216c46cc8eed1b360acc32a86af0956362a776c6f70dea3bb436e4eef86ca1be437b86f502f616dc2dd88310b22366c6c085b10dba3664776c49f1b1611fc26d4ed19b1201a46ef4ecb8b9e18fa2e4c8330fa6080c0ec85e71b5e363c2e48de71d964d447074ecb8406076441985e71b1e1f4c2e48de70b9601a47148ecb036e1ebc3f29275093e3bb42e688311da2372a776cd8f0b9601a40db87af0fca49d4185830104b2389465d8cfd01a2057469f84a91c1d3b463e986f706021bd418386d30dba0b1c71586df1c4e1e9c0a18d1e9d9738a41018d8f0df21bd412282491c4a2e562e6863e90631be437b817b06c616cc2c848138b3a11fc20083748b93080c6c786f90616140418684f7060213bc27e817b06ca3b2c6e585c91c52219c2c985ad0b62065470784931c42389c23f925d06ea00e41fd8401198a37f496383df04ae33f41238b948b93080c7658dcb06b60d946c78daf03b21be437b83010dea0c1c0bd869b0b920ac41648ed10b22164c2d685b11c42389c32a88311c4a204c771c2450c7d204e6c782b10b9201c40ec81b50f5a204c9ed86ae906309242f488309da3363c158830b0602173c12c8e25049202345b84ecb86ca363c6d786f90616140437b830d09ee0c04277830702f616cc1ee88670b2238a416485cf05620964712824916e124567658d7d122a3682765c3650df21bdc0bd8ecb0b2216dc2e793012446374a766ce2f1ac2373a765c5ad0b623b2c2df92d51b313b2e4348fef1c613b1e2de85bf1b093b166f5891d1bbd3afe709891d1bf13ac66c58e0b19f10ee66f38dcb0772322a754c5990b2e3752750d16908ba4eaa3a4c3210e9105b6230864501623c1c0b6846101623a843228e4c9d47079c034818a9d43118405886430c8a118c9568ebf1d4201ac7518ea91d8a3bb47688ee30b7a079c2cc8eb09d8b02c475485951dde3b4c2de81e71d63178441980d32c660914b6b4ea980d63aa4751d195040e4ed2750cebf08c64ab423080b10c8619147518ea09d533aa41db83c11dbd3aa676d83cd1dd13a8e9568ea29d43118405884631d42166c7628ea51d523ac2762ced11d5308a44d34ea188c2118c7508ed11d623b1c75291950b323b8a750c5951d423b347548ea580c23b12750c5950b7a3b2c75281e70bc220cc92c81451d5a11e47504ecb8b2a018c7698ec583ce091c0c54ebf88c64ab423080b10c8619145c08ea31d9202c44d382291e153a8e78083c11ddd32fe1148ec4970301bc0228203011d05b65c084610162190c322846302da32fc75180b103fe017466c89a704ca5bbc7688ecb0452465475f56ef831616547854ea388c219140588f06997f0f14b78416d88c202c4231816d1d46173c95483a70032003c29c922d197e33146618efb079e5bbc7704cbf87a20f6429c8edf198232fcb77c38b071a123c8b5c5af22fd3a8e77583d91dd105b65c084610162190c322846301ba05b477690691d6105b606e816d20d23aca0b6c0dd1d9a3bac75481e700b616540c5824504ca09a4068816d16852e0623080b10c8a118c9748eef08c61184322864301625bbc78383c501ba45ac4d3826f045209945c08ea319b246547534b8188c6094c068816d170145ae0408eb11e5e33648b5820eade30f0c77d56ef83fe3c1ab76c74d2b3535362cc8d4cadd70ecc200859f073600041bb418b8b7e062ab74c5370676490431495538f2e554ab1bc0c108a658da3a0c3250a321d02b11c0330b3e0de20f8c22903e2588a9efc033040216f49ef56e783ba1f3ab6dc66d10a62022b6cd6d92db63a323cec79d27ad5b9618282ff058d5b8eb7196e522520efc8a256e587860f5488f56e39d323a541dd8e8cada75b4c88f90ed078e44a2b70c28b051a3f6ab6fc28d2dbb120c56656dba1da0f3c89456d9adb23a641dc9102adb30ed41e18e84ada75b4c88183b322895b4e1c983bb2da55b5e0b580d0adab076404152758b9649d2421c4090072210c9c356d3a1ee0ed488f56d1845206228cdd19b03754f1e9e39414ac8714a4b219414ad9f14ac2a892271bb15b360ea8e8f03ea4322b65c53927915b26279856499975a5466556c7866e5b162949682ad87146c24956c1875a1b0c3ea56bfa1b241d40fa8e98a2db0c7c8b656bd86421c323a4c7490e1d45fe28a917ead771d3437556b98a520c542a8881d103e21c48be94150e02548634d9520ad6f09e49e956b58e8650c2b59c6152d59) (ReplayFast.packedGroup 6 0x593a0cdc249156d00b6911819b07624ba40cd802d036631fc6f3894387b2378a170c6451be9071e0a08d188337066c01682e11bce071c0d981d90dee1bcc4a18cf9264e179c41a883b238a4b24b778cc108f634e434b81411be2121468c4cf9833600b417080e11972012c06e92a719e1250e0cd802d05c2038465c804b01ba33c40e38de70b3200cc0ec819525320fec7bf85e68337071c170922303b205ec4a385b1032a066c4a180e101ba33149538cfc9287038406e8943199e4a9c6834cc180b2357a60bcccf2686341a4a1c0330bce20d48e2891b1c3e0fec660929919f1071e0e382e1005a488c0bd8dbf128e06540cd80e101ba32d49538cec838f250c170802d244613dc18384fd02f616cc4188947038207140e385d51bbe130c07080dd197233c420e92db012a453407c9212929349c432649478df21bdc1b296929287039c170c02d244606cc37c86f702f6322c63f83650bae20c42c885930b5a16c40ca819b191e076463b8c970bce20e48fc9215106a471463d835b00fa175c643881308fe49746418375000a00e41fd840718be21a464985b905c121a63228c9c85c3076437a86250bd24c8c32a886923be0aac170967f09bd21a6185830125320972016d2230366076437c86f709ee13f41c9802d191616f44348c870bce20cc92c847918d6250c63d83630b6620c493881c1038a175464984c3257e45346314943836600b49118c8b0b7a076464387b118ce013c60b8c8310d2179c419925908f231ac03c817b193a191c6478c87191616f40ec85e71066496423c8c6b0f62319c0778c8307260dac1f3859905f20c0437986f50c8a324c95f884318c6317c04a8029129225344a395310e9624bc4a18cd18a1a5ae260bd223036600b4645859910d216f40ec92791e5220d44198c5f238a49646688c931c6e5bac60b85ad191d38de2e886f90dea10dc31f825318c5305e2de86f90de64c24b758001191e305c48d4cd1836600b4645859903b249e44199259106a47142de8f2918be21a437c86f3086a38dcb758001191e5b5c48d4c17846e305a434c1b3005a322c3b8c3c1190d00b643492d5244621a402e8771106217547148cd10fce1ddcb6a802d198a383c405847b01ce4eac20e8dfc99a321a491187711062175471486f90dee0d8c2d992711c4a07140e085b719c24afc411849f19fa453469f477180ba21a49118dcb00665b543b792590ee247146688e0f1c3e4aac7138e290dbe38aa668c05d0ede49646688e290b8e208c1cd8d3f00f23bbc71292bf086a33f46fe8e2b0c8e38842cf884302ba49fc6624eef8df21bd42e8863f04a633f421b8dfd19c719147154cd18df21bdc37a85d52df21b5424f81bd19c2170c31f8e24982f0fec311486983b20f142f3922310d220c42ea81d9078a0174419925910764b240738c172556217c0708d291c12334406e841d25b6342260bc05d010600bc60b81411a39305e69e88231c3121a61e285bd03b2305c4348da11b6e338c0cb8191260200cc41a91c512360fec07080dd19624a64674486990d20f1402e93de99c716c437b86f30d2e11ec6a691b12ddd21a660b8dd5078a16f402e81d910d23bbc67048698fce1f943bb883b01060384434802f196a373c68b829f19c53bbe24f92232df634d4b7e8eef1bad5bf637b86f50baa0b1436e56fb8952371a60bc3c50b7a488c0ec86f70dea5bec7f7883324b2338424f80e1196a0374676807524fe02540ae80cf1a6a06f40e08823182d5bee0ec8cd8adf31bdc37a85d50da55bde2fc8374aa9b1bdc37a954cadeb0edc3d356f399065bc61e98c86addf16641e89318adaf0fec2d682370c4558ce70592eb1c0a377c8348cf4a7cb16542cb8e311c0e1dd46f8533180ee033a65dcd8f00b6389497587af01c233143f285c50b664f947078de708f232ec69f51e19b1e1be418583010dea095c67e863f23c2173c6f352e5879e383a96cc6f906160c0437a85cf20d2095c31f52d58786383a65dcd8f06160c0412c8e25197633f403980e126623312963c5b301c233149f280e71bf9488e0d9820c9e171bdc37a86d30daa127c15592e524e93bbe9558dc69ddb10241bb4ecb9b1236046c287751b25357e1e88d5e9b370f141e88dbe982f1b746eb4be78b2a177a5bcce0f078a321a488c2b1056e34ca2e4c6a71b72366c1578d488367076410181b3076217240a28911226a2de25bdceed1b8e0f246fc4b79860e0c0416383b1008a0c2c37b84f70dea13f476384c517b61b742d9838d0b9a09646a28be71b0a34e46f78de3055e09241e98b791bbe11842698b7a97cf0f041de8d8b1d7e305c5f34d459b560f046d24be780d2206c9758d44922305142e481b30406076448884f709fa1334763830706020b1c1d88bdb1d96378c8b48da51b0a34e46f982af09564e445f38d1909221b9a488c14503660ec427b84fd12213bb61e683d31b853b2e1e083bd1b1636ac70c8ebf00d249ec60bc59525ad2f6e5ed83b70782371a5edcde3079a36fa357c91d1c6117260a282031b1e36bc69f81d90b92379c2e581471c1e305c68f45c98406363c0d983b103b205142e48249048e38948348cfc8b93363c6d78d3f076217248348e250b8a051c7078d1f2722127c25582cf1c5117266c78daf1a7e0abc1838301058e0ec418582570d5e38942e481471a3e)) (q (ReplayFast.packedGroup 6 0x16f43d8948106e3384c2c68d8c85bf00b427784fd05be4fb424983708edf00b4718858d199d0dc61b882df000600b49f68e07072606cc6fc847f0c4f0f8c57a437380723bb21b8c2df0c4e100c200802d03661a7c57a837106e6051c3b78cc518be017466e8d4c8edf00b42c68e2110e6323a34fc0030b8d189e0168003048e06cc57885c787260f8a252c02d0802100c1cdcd230b1a328a16fcd1d1a2a000c1c981b3005a0be4379830702f6551416f85b1294e349c1f18eca85bf0e4c27b84fd05be130c69484a707350b7e25284a905be342c2e590651a2112961c984f709fa0e6c26290651a22129493a439b87c62bda16fc4a91a164194688806905be0e6c252c7e510763cb468f42df9a361be437b84351a4a17342c8949d11e9000e0d9802d0dee1bcc2e38003172a16f425285b127da3114aa28697050e1dbc2cc924d0f6220cc41c8d1524b2485416f8d290dbe34aa16fc5bd07260d7437c86f709ee1bd427e869b094e218c2618901162e23fc92d8d1124e23494313869f05bd1dbe25285b10dee171c01693ed172a16f4001839303661be427b84fd02f6345c6d0876f098a34d403384a908f21f3c48087e31b02164495c85d526960acc6eb476f894a16c42e3802d27da05ec0d980031a2e05141c983e718f6017442f876f24b204549558dd6894b2e542de80030b8e0e4c0d9802d0dee13bc37986f509fa05ec2498ea9094a37542f188331072496490a84791a6a20bc2418d1702860f9c63d8ecb255633841438dd7093e368408a82df0afa4af2417cdd509fa13bc24981b3005a0be41838af507ce050c68b8c491b4112965ca80030b8e33642de81b3094a11fc2408c971a4e050c9268d471066496423c44a5972a3aa42e384fd09de124c2de8003072606cc01682f90de60c1c57a88fb16220f9c02284a502860a940d58acd0b5a20bc3d88d26905f16f41ae882f0cce20d441987b110524714b7b8d22894b1bd458986f3162216f41c986ed09ee13f42628b0b094e12a425284a11a8e314c7f78b0f23fa20d437591d1238a0dd428983ef0eb621d4a0a874d15cd2e5600185c7072606cc01684f709de13f46e58b950926389c23f8af507ce34340a184c51a7e12a45854d0d9b5e389c17c83071a3e3126152828f15992e566e580030b8e0e4c0d9802d27da551468f848115ea2e541f34c458b623112001d52b0b8e06cc016800327da2e546868c4903fa3452686c02d0366171c00193ed18b22e52624c02d0366171c00193ed172a16f4623c59920cd2e566e58d1f0902051469f84a92762159c3b945a3894e46d440540038b8e06cc0018dcb1c4e2e542d184a90ee6200e0a38d1e8007000c0fe8db68007000c40185c7036616f40f38d8108fe4ec2401c003028a1dc669781eb1a65000e2e384fd09de124c00186e703fa13dc1c984fd098636e43b88da0800716f42e381b3005a41940018479188d000e01685d52a2a0aac27e839309ee171c83284c50d3611240d986f30dea1f843f191c5257247e4624806718b211fc92e8003100531660fe8da0989300b48328c4783fa34ca401c4a91892135c623811d0a1a5b3a2e3c1b30b8e3dfc7078dc71b5607f462c85970b7a1bb47f78835106620ec8e2925925925bd44018d1d028e321a21dc43b0f81200e2de8033263233046708d0d06ee11a429683ef0a1e200a08ad25901a61be437b86f511ea2bfc2c885d50b9a36046e992470c5204527bfc5c71c32385c2d88c450dbe3872765cafd15ea19ac56548238dfe2b3a2e3c5c70d360e4c1ae81b3005a13dc27e8dc71c1e130c6d585990bba20cc92c88231a7a53640fe8e0f0bba20d434d86f511de2bfc57b8afb0d3a1ba499186470c8a384c2f48e149c6f36bc34d839309ee0c0418384fd1a7e133416584ad05662b7258ecaff08c62c72431c06910c5366e6d98201191d31760f4931a988b00b437b86f327da55143474ab79c7a4fb469249439bb638749898e3e9037092455d477188fe129c6224247805a1404277842b0b1a10a20d9c771048e06cc3d6cc8b1bce0f0c5bc4771848e06cc3b883c512851dc63b88c7e8bb7366c63f83b718f50b6e9318c83078a377a123c1b3005a091ca0282db17b6379a16dc02d048e50140d982db17b6372a16dc3b70ee9091e0d982471bce176c03681b31a7201bc6c2806b19e200b427b8301060e31740b381eb055e0b1c52c80c115b5091e2ed8287060201ac036806f005a0c2c1838247078231741638d8b03d634f440d82af0f5a485412b82db04d22ada62ec1b31a89091e2ed806b00da01bc01683010616095c67e8d8f048e34fc6c78301060e31746d74775876a383a2edc02d008a0ec404741b3876206cc71b8f7e836706cc2ed92c71b95176e0d983b107ae0f642ed81ff072600b40bd8dc71bfe16cc41891950446251c2db85cf07f63b2c70a88310b6e177c02d919507f600b46ff8223106a20cc41f80d3269a0e4cb1987751c253b2e7658d97244717a4aa08be68bb706cc1b2839307621be4280830d09ee13bc0bd85930bb616544a388671d96488c6e18dcf0c8e376a911c02d06020c1ca02916927ca1a141648dab1c3245361588ae09eff06cc63d83b119165bc4641802d1bfe16cc18582f90eea3bbe425823e836706cc1e883b1079a321c71bc02d2c9d33e60f39390836700b49728c8b0762) (q (ReplayFast.packedGroup 6 0x3452031c02d00c503be002802d022a018c002811506ca16e401586250b2a06cc016830b060205ec0e38c7b03fe178441988391076034c9ab91f9259209cc6c08ca50bae1f5403e8947055647542d8849f1baa371c9be8d1701c24b740278cb51a6a03bc6a84273849231f20e3c1c7036654ac6b088370f6620d48e28005022a16e401586250b2a00b427786f30dea13f41ba9623261a101c2358c6727da124c2fb8b1115ea2c4c2ff864b08c609cc58683512d721d420e3c1b32a56358441a91c5005a071c64387d108fe319c9f68c9688d709141248ca518e5071e0d98d611066211441a91c506b6001408a85b9005617a42ca8003005a1bb437a803312360ff420380dd038e241c316862b10522c7412282490a4e110c2358ca518ae4fe20e3c02d036600140158d61106a4714019891b022a037420383fd10660d6c2dc85e90b2a000c0e385f88c4f251c68845f986160c0457986250c524ba412c8aba838f1bcc23185f90a66110c0e38769163620842a845f9908a1bb447c862f160e20a412282490a5215442358ca5103e315c3ad41c78a66110c3f9876922fa208471185511045045600181b31b7e04546b088351076471496485f918fe06cc6608d390c4e37c43d381c68c4f00b49f68d190fa2378a2fcc0031b7e06cc0168de30bf21f449f68d188bf336fc6f887a70b8f051c68c4115800607f46d2402b800600ac6f586471be900ae016802b1c42163466280e100c6322a015c3650df21bdc0bd802b0b9e16442d686451c7503ee97492d8805705ec01580fb128e16b497483df1b3503ee01681e703fe31cc031c3df2c9d00ae07d8063005a00ac717858d2cc233340708c92805706cc0168d61106a47140158115006600e46478c711991045601581b3005a04540d485b11c6249747094115808a012c64780e1199100ae0d9802d284e04540158c6c81f706cc016830b060205ec6e78dd30b5a251c6c0825904921f7c55d805b07be31ea031c1b302f6018c76685ad128e2452031c835238a06cc01680631c5e163466680391c2a1f4492e8ab680c716e41b2802d0df20c2c28086f7061a0be427b84ef02f6018c2e98867282e16c411f8e3118e2323c63c8e1280c720cc069806306ca00b418586f705f213dc18084fd02f632942eb87d500fa251ca0b81a123aa08fc6a88135098d018e016830b05f20c0412c80630c8e08fc6c98c71049231f46474063836600b46ce824918fa2aec1ef8c9c800b000c0d9802d0df20c2c28086f7061a13dc18084ef0dea05ec6ef8dc306ca37f403180051c0216b4a0b894710ce16dc2e78d8904b2382470281e7049235845628abb10660e840698abf0d4e06d2002c5f70c9a018c0bd86f70df2000c6ef83650b9e16440cf8dfd1b4e07f407d8e071b8606cc01685e7106a20ec8e292c90f4e346c00285bf0b76362470490651a7633040a38c82800b381c6e191c51bfa16641ad84ef0de613f46fc849324ba11fc002837516222b342fc95d681f7000c6ef8dfd06ca370c01686f90dee05ec2d893ed128e164468d85b71b12369c0f587b11bf1018e6e180031bbe37f42cc8247036600b417c830702f603ec65e81151c020dcc8e2883500c6381c2d893ed221e251cabe8d891956320a031c66500c5045637c86f32cc903ee6fe802d009606a42d8858d1c02091c031c1151c0e370c27786f309fa37e4249847f16022abc2ff8b10800703ec00180631bfa04560fe8da681f703ec01685c70802100c08a8e210b1a331208ac11501f6171c20186268b8f04540318003072600b42e380df19fa3cbc6c781e519160f8c73845c7822a171c313c0630c4e037c0fe8ce88c4f018c0018393005a3cbc313804b0d4207fc34f8c728d43079c031469f80d6060a313c1e71959171e31380fb0006091c0d980a306160be411f83930b8e388411583e316a1189e07d8115036619042e38e2a893733f40f38ce4822b03ec0d9802d09360454717858d199a38942e3c5bd0b32329a08ac5f70229126e08a80fb005a163416f80630936100c0fe8cb0893710d40018247072606cc1f18c1285bf039466241158006193207dcdcb18b2018e0018247036600b416f8dc301f6345c9f68dcb0b7a3aa408a8cb50bc220cc92c806325b633b2031c063086e4c2208ac0a3005a0b7c07d8d17009e000c0d98115044608aca138dce822b0c2c17c8ddb0b8e04545558641047d03ee00182df1b8600b407d83e59b9e16340728cb4822b0f946e140fb81f6000c16f8247036600b437c86f70de61bd40bd85f71b9616f42ca85e110661a7c47a8afd15e217fc555864d093604549388dd70c4e360224dc1b3005a13bc37984fd0b62067c24d8ecb1ba9189e92c80d306ba05d495b92750d421a9c4148b230bf22c121f2cdd3086a2bca16fc62705be00f407d8003048e06cc01684ef09fa0f942d8849b0f9e16f441794cd1c0d20be98791b1291d1f3e6fe8e270802121458043e58c4e167c16f803d000606cc1f285bd0bc24c3441a8481238a4c3c6fc43e58c4e167c2fb82df007a000c1238393036600b437c830b0dee0be46fe840115e223dc1bb83e50fa61f5c02288410352088c9a68e2524e208fc8f08fe11b1d189e16f80030366189c6fe85bd261a12046fc462785be03ec0018393036600b4aa287cf1c1e120431347cf805a140427b84ef09fa) (ReplayFast.packedGroup 6 0x20c42db81b3232a0f841ed8c871c1e378c017820100ba020c964883b0bc2165470986471c39001620e841b000900ce001802d1bfe0c2c17c803300c74eac20e8c5a806b11e46994033805a000ca0282f9060e4f4a015c115000620c401585d5031600d40168003280a1bd4077802b00661b5c27e84ef1ad500ce00188310056175436085d300c600ca077c003106200ac35f8035005a06cc57d8b0906f61134581402b806a000c418802d280a06cc27b84fd243a00ac0778b1515f6091e1d084c281df00ac01a802d0006501408a921d106206cc27b84fd0316175c2618c23187e0dec2268c34805700ac24f8273048d00ae08a802b1c2603bc1358e150c823872135c49f04e6091c6f1843504d509ce019800307ba4d12123c033048e12a425381451a9109ae01680350006501490e8b08848f37cc25581451a7100d601680031bfe16cc1b186f90dee45a49d58035038f49c4a6e403580064eac8b4802d1bfe537400193ab005600b46ff80350c32384a01ac0031062173400185b30066132c9d58115005600b46ff81b3031618646f58db31b264d4401a418b83ce07f46be411d8caa4c14940866c822b00cc001802d1c1e062c6f38449106250142d98dff06c606cc37c86f709ee13f46d781151b1e49c42ea8e251c52130c21a84a7187e3ce490e93aa822b078c9a892531c521734712403381ce00ac0168c8f0b1a039462f402b8892000c41885f701ce00ac0198c7f005a000c6ff85f706160be411f81b306c616cc41880e70056322c2ca811d012a16dc1c981c718e604540f38ea30b9a091464c8825279a31aa0e3c0030bee11242d983630df21bdc4a4411d9916112437c86f718c63a944a48c72805700b40018dff0bee0c2c17c823f106206cc0c5802b0ba204740e38cf11bce36142ca8ea4838f00ac01680031bfe17dc18582f9047e047441885cd0ba216dc0d981c7086e33946848cfd093601a42ca85e11066034c92c93051d61071e0018831005617342e8802d1bfe17dc18582f9047e04740a283010616095c18382d1038e037c6728cdb056e34220e3cb7504ce2b6a015c5f7005504760168003280a014c1b1830709fa05ec08e418b805a000c1ee964e823b01ac04a927f24263f94a5e80f8822b31fc6498c730bd210d4124931f248d018e27b83010dea0c1c27e8145058e015626286d68067173c326400586160be411f40038006039c0024003800600cc63f8005000636fc6f380631bd601142248247036600b402a8cb9022a3614839928719e1045600180051bce018c224864d000600b40028f2f01be33c202ac5991086036402a8def1e5e33c2031c0031b7e166400281b3005a163465c8feb238a20d406c8cf100aa3cbc6f785b90bb901566c28ec7038d00ce002802d02f600cc02a8063191e31ec2c685ad04d6317c4a385b9038e31ca031c0050892091c022811d031609ac0318cc9250e037c6804063823a062c1358e1302f61bdc37c83651c5e173c2c885b11c6211fc0318599000a112412384031fd6471441a8071036617742df81151b2509ae1b28005005a1be437b817b0b1a16b44a385910b6e173c6668d97038f079c794418b86ca1be437b817b1b9e374c2d685cf0b210476002802d07ca16e400281b3005a16642ee8835238a3fac0c587d1023a1dbc9f6839a831700b428084f709de13f41b8411d836616e400285990bba20d48e287a708fe0dd40a384a480c700b427784fd2a8a4fb42494055806600140168e210b1a0b7a019c365000a06cc37c86f702f600cc02a80631b9638942e785910b62389c70788130fb247340a281471a7e347c6d7828f2701018e0318dd302f61bdc37c83650b9e16442d88dd5036600b427784fd1b8e124c08e8d811b4207ac42c8d350286368417c83071a2e529c14796dc823b00140168f2f01be33b2031c17b00c6251c2d88005005a047471e8f2f01be341a08ec17b00c6251c2d884fd09de124c00284010892091c0388115090a11fc0a38d1c822b05ec4a385b1005a1f542eb91d520c630c2077c1fd1b55018e00284010b2a17dc1b28449048e06cc01686f90dee13bc27e817b0c9a173c2c885b100c636646c58493102611fc07787d7160230c42b788410ca61d34300826b17f1018e0f3806281df204c8e2883525e9018e2df85cf0b2a1be437a85e1106a471498780011dc6062a02ac0050892091c0d9802d18f61004a9583eb15e100ce2fb8625000a00ae224864c800b000c00280550056379c0318c8a805701540018de700aa03bc7128dcb00660014015859f06ca06cc016830b060205ec4218cc50096045465285d70faa01f44a3825d1aa2475415585b124fe03ac24f81351c4e055469f8e0f00b204749ac8e1e822b36bc7128d8f0b8a092483040ef80aa338c0024055800a03bc02a8dd30c8a376a02ac0ef000a0154001811500c621a4649405581de001402a8003022b0b846f74055810203bc00281b3005a54ac08a85bf0b76071c8e285e710764b2402a8d8b1c3233048328d3c838f0204a9581b328f50456040952b005616540d991b3010254ac1b2802b0b2a06cc37c86f702f6178441d92c900aa38542e785910b6219144a14055836600ac2ca83730066387c3e88115198220f406e8d5f038e015460b8d46838f00b40bd85b127da189a08ac02d1b4236ac6db87d127da)))) (q (q (ReplayFast.packedGroup 6 0x402c7db80ed27224244101905304521684145803b24aa0b7c3d084d50efd101e25283b1003e005c0478363023a0d9485781d906c604741b290e5080e10cc25286470c8a439c87485950b72177c41a8435028e48048468fb1040648d4826443586c604741b290e50b7e12940a283e5200e4e440a38fb0880f0474057802c823b00b41da83c7080e10cc01683cd076a12941d88365003e005c0a283e5011e10d40a381d920263eec08e9059040642549c885c50c8a44b221ac397005910ce016836506c610cc87683cd226510ce1b183b5078244321f2c02d094a051c242439786c60e5c1da83c121690e5e1b2836321820f3485740af86ca0d8c05790e507a64382057c3c1077643c2016c363015e00b42b7436f8a3206de29c8564805b1a7c057862d03b212941b181b7072e43e47b891510b3e0f9432291530b8617a421f824b1c0610cc3368847213e0dbc9008203219e00b483743e5a2b20e5e0db869f015e0d8c1db8f5921f60e5c1b180af076e18b425281b71eb21a7c87d83e520a242cc3cf9235028e3ed21f2c5bd03b2080c84785470f560e5e4248e0307ca43f20dbc01f094a1a7c057862d03b20d8c012843507f6033c1cb85bd076e43ec2ca83e521fa06dc10190510452488a0dbc5950b7a09140ec908f00d24b5c0db43e58c8a440a1cbc025003e033c05783970b86172c8a98253213d0e5e34f8025003e10d406780cd072e19148ac439786c643e48a8859f048a0d2c1fd801707621294057862d03b2454c336839707ca2e0484f91ab036e1ea441f92a7270e3bea1f2d1510b3e41bc31383e5193d19b68a885e903b210cc317909f108e080c41f8627269910ce2e18432886b19b41d8836306ca223c21a84648d3f191c8ac8363015e0edc881466d86ca0d8c5ed8e0e815f0d941b190e3094a18b4336909322420f24889820320ae169c01f90bf03b2005c012869f192a1eec0168ee9044602ba34fc365094a0d8c871862d0cda424c85f820320ae44843d091cd0f3e21041e491130b4e00fc89486450c8e05140a39125224640447dc8229269a0a2c076836d01f902be0578421224519b61b2836321c618b425291210b7e166485f81d9028a404496b92ce8c5b12941d8801f002e023a315c1e32131189e837822922a117e60f790c88bc3089c77e456f8ade43bc1db913a8adf0ef41d990f8894b0d8c1b284a50aaf296c1e183d9079e4392252c55706ca0d8c252855d876a0f0474144d18cfa13422abc36506c6599a268c36306d2585a252ce7d09370f34745443586ce0da421a448586c60da426984d1117e49bc459446b8a560cd4b26443786ce0da42ab855d0a0910d62af85590a0910ce0348249109e4baa203c36506c643841e6911487cb525c9a6439b87a254d21bac3751cfa0eec73f4375878e0ed47434373863a5bb21b8c0c1195d0b8e1b2836911c2218447242e186ca0d8c04683e685bf1bfc49442d188a6115c4a842738a82591a135c041295107c62d081f0840316ec1e68c4683d301640188888838f11b4aa393c883671b7c2d4870725490476890828b007607bc8998145202604743b087a3031a1684323912a823b03b401d9381191a03f4872912f08f6011c8c14115892a500c24b40ef8b4200b2031c1f300c5020e0f790ca80c707bc8674033807e0de2017c5190e9100b611481ef24a900ae2e9882c800b014c0018cc728ed000e0bd86f70df200b40d9800306c637fc2d9940510620a1c01580051bf2369c017847b22d24eac6fe81c706c61be4280830d09ee13bc6c480330996219c64187b71c1100ce6c481fd1bbe3b449a887df1c121734702402f800a00ac6fe8005005637e40018831036600bc70285cf0ba217346ef8ed110163822017c02b000a37e46d3802d005e000ca0282871bfe06cc31281fd0bce20e490a91f905c6137c1a8854519d61a1479c93aa805f00140158da7000620c42db81b31c0e00bc0fe8fee805f00ac00281b3000620c40169405050e37e47038597005e381441a88530cda195470485d30baa377c8e98d88805f173c2e885cd1bbe3b4408e8e08800b000c041802f07b60012017c0ef005a16343238c9d01c23352002c0ef00c600bc002802d0006501401993ed106237fc0d9830b05f204549d5841d047d0456143847b0d0a266410081eb18ce31fc63985a30baa3262077c063005a000ca028053036613dc18084ef060e13f41f08e711702593c04791691ad601b457d93c9058e1dc40b38c2317ba04445444063805a000c2d98dff06160be403183e1123a3bba031c02f005a000ca0282870b660d8c37c8501061a13dc277817b00c6379c4a388671916363c3db8e2880c700b40018dff06160be4031802f000a00b4001940500664fb44188287036611ec68f8c8b0b4638a42e685d51b1e07a465d4083800616cc0168dff06160be43588eee805f020c0178dae810700140168003106216dc02981b307c2593c04791691b4a01b423d93b11a6500be0168003280a00cc2d981b302f631dc0178da5128e0f6c6be916903da1a1457d402f805a00cc9f680031a2a31dc01780050b660d8c0d986f90dee01740778db92556202c3f387e508f61ddc41d93ab0866020c20d8d7d1b3649c48cb8db481df01740018831036617342ea8db50fbe35f2002c02d000637fc002802d00664fb468e80031b56) (q (ReplayFast.packedGroup 6 0x322c1df8de6909f13bc27e8ec0908f36241e98d8a9087094c31f483787aa383a40dc003106e206c6b648378452089c664483180060c2c17c823924d600b2417c59f007e08a4a45481b845632a2162c259103505962d7894680b3000c6bc8dbb058a32740fa882f1c56166c41888371bea55349038e1d1a960f6402c81651b3a083cb604837800632446bc4831800635e471582c5193a20c49748c911be920c672088310dc638ac6dd80031af20b1464e81f51b3a082c62e85550f520f449008ddb246a4d1c69548319c5620bc1628c9d000635e46488df51062083c3ea48319b76000c6bc8c9d03ea3674105914c905f0b1464e8e2b105e05f44188df5128e000c6bc8dbb006207d415583ab1c7e16bc6ed83d10b5238ec1d6812f1a9601640f848319c56000c6bc82c519223272417c2ab1b76000c6bc82c5193a07d418083071b3a0b2416392071bea4adc3d792c9122e3872162c8311b3a4ba400b817d1c3a000c6bc8dbb03de0be418083590df20c2c37b84f70dea13f46fa882f106e210c26185d522e20b142c886eb0b5216bc7158e3b0476376c11492c3167a0b4c5a148439c3a37d441788372dfa390425386e9184520de6fa8e1d1b76000c6bc82f909ee0c1c27e8d4b098a12a40a38d2b05420a2c5e348319c3a000c6bc8dbb028a352c4188df5105e5b9a418cd4b00ca36ec1578301060e06bc16388312a9a174c0d78e1d000635e46dd81ef0df238ac10386eb111a23a44168dda9063352c0d78e1d000635e46dd81ef09ee13f472084c70956081c9d4482f878238aa3e7c57d0da5155618083070d360b2492b44d188a61552219c46d0925102600b823f047602548ee4405802e0d1410a8279231653840a996a92b2200a4b2295aa88070d0cab4436586060bd415042e580a637fc94493b881ab005c0a580d485c30b841728ef108023b7a172c405081243ba170d13d1dfa100c87d42dfa4ca45dc920401f828a132200bc433002e007c0b84017802e231416f84d11191005e417816b117e0d9400b893d05c209c448084cf11f9005e417816b002e0d944668333117e1f3c6d68d7f103a209c34d88710ed60b941a38127279e2264189835505b209a4443943d1125005e0b58016887714bc37884690a12152c40e88710ffe1c6438b84af05d610ea417c01f1145209639f8710802f005c45f434986921c9a3a1c74306591fce13a82bc8edf0d0c3f9458b868246aa21ac52909090d9e3989228804b1434a67401f82de22fc00f850d0ede5ac4464401f905e05bc45f884306ce11240b788bf0a56154440e9179086a526c449834122f232bc05b80250b16007c45d825b060640bc99047f98ff207bc0f981db210d1ede3a686e8886b1edc04684348fb30d0c3914367a93a10d2171c33b0c52030c90742d18eca1c0a016c30b104900960128433117d00963128367004a00b43b79677114600b401283670c4a1f62016c36705a1009601282e30059129686590b1076e42f2171c2e3293900b6016894c85c7009417189630c4a0d9c22487d905c60d9c22480250c4a254c498883712c50b8e2248367004a189425282e28fb305a43ec42e38ede0b8c91388cd285620c2171c5510a520b8c0b48934908b14a438b4843804a233241bc50b2ced1e9e19b92de8ee3151423243678ee20d9c32287a68ee3009446687710c4a232428692df06660cf4418c8a3105f05a44404825800608ea411d44d2895176e192941a8773176c1dc480b80060c2c17c823a8fe70c84a9447d98ede4b7c19e88808f9f142445947b3878a39fa012c7b3002f231400b83510a8a007c0128d9f019e50343dbcd9508691ece00b83510eb915362a687ed10411ac61a686b08f5748e41aa47a7865a417a3cfc31d2a0d1dfe1a7825e810707cc04147778ed220842a64583a2f24e9a00bc0170b061ddc00f8025019a1e7c3bf88868f3f0d0c35882f52a0d1dfea83831f04da099c48547778b06009400f80cd002e23b413389190c7223b4a08826d121d160e0b488a2802f0b8400b802d125d005e2c180172a0e0c7c18e81ad297e10d23b8c453115d1dbe28588aa8ec3000c9dd4369868e4db21b2c36506d209ca3a4c3270c2e1c32397c32727090d9e28f83668e0f1474360c7470c2e50c2358c63904b91a863a388168d3f06a4153466d863a503a316c4ad2049151e0c882a686c70ccc6bf42df894a228c21988bf02d20d8c39b8583002e0b7c143843505c206ac2c5801f004a221c44086e9115e033435e80c1113a4c8416a8f2a86c710d40b482e30a1a23342a388810aa20cf440e9179283e22ba16fc02d05be229a172c89d119a372445c42df85c21294219836506c60f8c16f84490a1a228cb5d866d0e9a199437481690d360b8c2a8881d103e21c48be870105ca1c64316466d863a2262316d59b1126099ca83899c8c4f0c742d0c34306b115be40f917d1c45151e1b2836308920f8a171c5230a5214ac29282e2894b00b445382e104e2221a242c4570aa110fe342938886cf0d9c1b1943e886f146429d872f0ac910ce2198435805a229a219c36506c6118c1f144078d2e1baa1f2c33d0182483a1cbc1f303b6427a08ec539098902be1a09260805b00b408e80af005a101c1e0811d086612941d88365003e005c1b1808f03b2223c6e58437072e191c3229105220e170c0a283e5028e) (ReplayFast.packedGroup 6 0x62e974805a82cb348c69485bb105d03ee02d805d0372016402e805b02ca03ec33280030b2e062c6b281f706a64ba46f185bd23da378c1de8b790006359442f81888317059407d86650006165c1ec83c107a64ba46ad83b918fe377c0fb891d1bd619146f785b917ce20d490096d082cb4ba46a240fb82fa03ec6d58d451b6e0f344a385af1b4103ee0b2818b02fa066c1e083d3079a03ec0f88213044e251c7628bda844f16bc2d48dce8427381c3578dd481f70f341e0817d0426251c11385af01f638f2113c0fb1ba5084e00b86f90dee2f6c6f88def0b5e49c20f8c19b0782000c2dc92e917b637c46ad934703ee34645f392092469066e70b819b03734ba45ed419b802e000c6b281f70b3605f437c86f70b5e4d1c2c88d1d0b6e47b491a416582fa0f641e283d11c2e378c0b28dc6831705f46438c9707820f3463f816518f5016e02e805900060c2c17c83070316066c105805b10a607c410981b9051231bc6438c97079a31ec2d793470c8e212c1508c67191e317c12082268513000c185850105f213dc277830709fa0f641e88d651c2e371c2d793470c8e212c1508d1d1c2609046c68227851608b455242139b560f6463b41f198e60f646c541b980060c1c17c86650546082c0c58301037231bc643828d0782089c63f9207058e31ac1578ac68373000c18382f90cca0a8c0c583d9078a35946f1803106a64f5c0f8879b240e034c9678d3c80b70174001819b0416062c17c84ef0de61bd418384fd11de23cc57e8aff15f60b2415188590dce2b2c34d81870632168c76586670cd6124c4188aab03720a3402d8d651a9e14bc294843d23f613620dcc0031aa631dc11480e71b66369c20d907c80b7000c376828d051231546378d4f0b7e016c21e87df037220d438b8337264621f410987c28b4721640c580031b6e325c6b98d99006210f494e883c859301740c580030336082c57d86f515fe1bcc57e805906020c1c33286df0592168c56c874b0e9a2be4571850d062a257c43288711b52372452e812915ed17268d18dd8833705143ba800300ba081c0c5805905f20c0437986f5060e0b1c3d6874b03362b6457e8aff0b462be4571869b0b9259f418a82a310fa2b2c3b587a185a6567a0cdc05900ba1dd43d6874b0602000c103830b05f2066c322864704b208ec59245df8b7e4e420cdc301060e0b1c001805d040e062c02c82f90de61bd45bd8847106216fc3d0869b0b920a8c42c85df1066034c401883703362b545698ac9159e0cdc2868d7f07a65ae241bc0031aa60abc6964803954e2b5c13181b48f432dec00182f909ee0c1c27e84c70dce4d1c15087a112222b1c56f8add09a635946d5828b1a391eb61808307058e000c103818b09ee1bd427e86db00aa158c26385a316422b8458a86a70f4338641e98e088eeb017402c83510e9a05140b48003040e062c27b83010dea0c1c27e82c700aa131c5748b2114c65494570405589ee1bd427e80548b9313dc37a84fd0dbe0156aa680548b471bd457f8301060e0b1c56c84f709fa131c2e48af68aab1bdc27786f309fa1a4434985af09290ffe36f8693254612520cdc35307a6066a1dcc35307820b6a1a9cdab051a385a16dcdf1051a3692162d4ef012507c61838301059236ac6c581f11c31089e64c800318de31dc180830718e60b240f8c1dd07fd066e6d3828d1c0d061e00181871aa635cc1478d0e830f497c14682911a2903f60018d75051634a202ec05900060be41838daf00ba066caea820700de07c416282a1002e000c6b48d1f007607bc18582f9060e13f40a280891a7e03e470780ed00520b6c6628239044e061c59a87a101ca47346fe80fd0ac6135459c42db8122383c68f80031ad205cc04a8cfd00be48ec6e5884f083a037c6fe42c5828e01720f8c05d000635a416d8dae833701740018d691b5e07bc0f88dcb03360b1416d8aca858b0b1402e41f1800635a46d781ef05f20c1c1a9969f03e10d4e0018d69051a0a2c71393471a3d066e0cd87751bcd066e02e80031ad236bc162819b05b70a2c40142c580060be418395048337000c6b48daf03de1bdc18086f5060e07c4974819b240e174c16386d50dbe383c6e584ef09fa389c249847f1599066e6c78daf06020c1c71482c907fd01760018d691b5e07bc17c83071916083c018805d0546389c14693d715961e6c069819b03e24ba41dc41f1800635a44188aa50452089c430419b9916000c6b48daf03de363c02d927b25d638a471288630c8a0b6a02ec003041e322c6b48daf03de01740cd8dfd106e4ba46c788630aaa38a202ec0031ad2322c1078daf03de379c3d6805d11e20b142d18dcb06a6347c0f88e29028238da0f8c017000635a401886f90dee17542c885a903e23882162c0031ad236bc0f7830b0602363c2aa8e290dbe3c2c2e682c51c49066e6458301060e066c97488630591066e001820f191636bc3ea88631b1e38a41588003041e35a46d781ef06160c040d786451c4a09640cd48639b1e000c6b480311b5e07d437b83010dea0c1c90385d31a7e0b1c15786d50dbe0eac71345a3802e05f40018d691b5e1be437b82f90de60c1c9a385af0542347c2c886970516175423d8e290b46383a430ccc524d6388242fc0031aca08a475f8bda90b3000c2cd85971ae5214eb7983d707b237e216dc2db1bfa))) (q (ReplayFast.packedGroup 6 0x538416d83590c8a0dd2278c07700fa095a1bac215020645d418e8341005a0a4c187814b09e20dd428184292a7e067c02483e902124da21bac341042a040c8ba831d005a0a4c187815323790a262ab83752d4507ee2ae8e7c8313062414481fd03f639a2144c189208e07fc731418983de5652081c341005a085418e804929c20b6c3208358805b0c7418386f30dee000c1518189005a16a408196ed0d1d040e18e830700060a841a0830b031208e4ac883590206218a0c4c31d060e000c15082a30df20c2c28086f709de0d041ac886700b202c412e825703120a242d786450851219e1a0831d06b21d34433486984ba55ac20d4867863a0c1c00182a1054600cc37b86f3028e042434785a9298254ac40d8ab090c7000c185802d0472190416d48618032003c056485f887e46545d9485984065452429c10922fd213e37785110eb514b62968451072a111a423c2fb060622ea304c21d0c1120f6269845909c118f635c863d2d5d1e3e1b8878f09a120de3dd87248ddb1494376413388ea04cc26348358d961b140b2482f8a56538a3b2c5290a121d9471148298a7e1c82401d181248108d61188235061d1fce045808700511f7e38784e909e21c948cf82d08f8b161c13c85890afa09523e1cdff2cc210b23ddc5cd238e17b40be47b9851217b433a86228f6301dc8f947ad8bda173c0b24775885a37a40ea405780ae5ab417982f124561c8c31a81f08ddb14242a746af860e1bcc17c800305421a5a333c539208518ee32b86df0db117fe2f7809907f1005e00b94948bc7005c7394181802e06022e3c0172965168e00b95988b37005cafc4131802e04c22c8c0172bb9154e00b8fe489b7005caf444d7802e581223cc0172a6510f600b863a8837005c3e243ff802e4e0a1dcc017298d0e6600b8cee86a7005c9fa42db802e3542168c01719e50b2600b8dc08297005c0a542bd802e4c2a144c01719bd09de00b941684ab005c9a04241802e4bea114c01726e5089e00b933e8273005c09c4213802e476a0f8c01728bd073e00b85528373005ca37419b802e51720c6c017127d062e00b927c8313005c9384187802e48f20bec0172461059600b85908053005c0144143a3e2161c1fc40fd8a7e1aec39040fb80e240da02ec59b241648d202dc50d0a520b4202cc049254d00de023838a806700cc02e800303fa07cc6a94035a7320b2c0e7403380b64ba400b8035006603ec02d817d00ba000c37c85010dee13dc27784fd006e4ce42de805901fa0a1c0b285d50b2220b42c98187255e20cc92c847919c234b40a18c6e82cb005c27e8501000613dc277933900b205f437c86f70de61bd42618c2315ee309c37385af24e2164434b8d71038211ec5cb84db0c524e9207ec05b006a00dc27e8501000613dc277933900b200cc07d82f9060e03f434d84c318462f1cb4e86e681fb005c02d8035006e13f4280800309ee13bc99c805900ba16f41ae803301f605f40d786f90dee0be437986f5060e35d42ea91710b2220b42c985ab05464abc1cc8d6d124e2f2c5e68bc7106614cc26286c3021e075c5db9307066e2cd415e85fb04ee20a202cc003093e129c2548d752dfa34b201bc01700ba016c01980fb02fa000c37c86f705f213dc37a830709fa166c01b85af268e164415085b70baa178c2618835240201645658bcd178e06340e2803b176e1a9c6944059802e01742cd805b01f61bdc37c817d006600dc2d785910b6e178c41c91f91066496441a92010de6000c18382f9268e0a8434b847b09fa13dc2ea84c30cca00d437a805901fa4c14253800115ee309c612839909ae1eec0e0850d299e2e5c432887124c903f66d2828b1a31016607e8db8806f005c02e859b00b600d401980fb02fa06bc00186f90dee0be427b86f5060e13f415180370b5616442db85d50bc6130c373883318462bec6148bc924b214bc0e282db08f22f7425383370fe500de001830705f20a8c02e859b00b600d407d80371b6637ac71885bd255e0a3441a88331792480492c86e7031a11e40008d43073a127cb7e403780ba166c01a80fb006e0b6c0c385bd255e20cc41d9259259211e402c81411a65016614689171a8e050c64b403780060c1c17c82a301f608a40168b34806b00cc07d805d0006140427b84ef09fa35946d5859b03ee062c6f192af106a480491a8d1d268e385c1a993d7031200dc6c6926b00b100ce07d805b00ba00d46e392e9000635946d581f70b361bdc3798de325864abc1438353106a47149008033193e11ec34b85a900b308a4709403581f6016c02e80590316066c2cd80351b4236fc0fb85bd255e20d4419883b24024964964923508f2245c68b8d35028631ea01ac1651b4a07cc2de859b19b24abc3d88c77106634540a19259006905962cd86f709ee1bd427e81f704aa05940dc8cd91be207c401f859b0dee1bcc8e292010066327c0c6847b050e1a5c2d482291bd506e62cd86f709ee1bcc27e8c7f192e4b0c9578287106a471490080331c5a327c23d86970d2616a436f8c8f098632642ff84a7184905960fb8165037107c641a93951be61b7c8b841b98f72171a0b2c1f70f7209542cd86f709de1bcc27e92c3255e0a1c41a91c5006611ec0a38d2707fe1a5c2d481648337000c28084f709de13f46ab93390b7a000c6a981fd19b21ec463781471a1d) (q (ReplayFast.packedGroup 6 0x20060b7893282b30cc42bc857310ea1e443e48dd902b24d5448944af918e12bc4008aab066205341b0835f116222b4a0f8535109e1e42400c8b706b60d744968801036d24b63a588c292570fd41094801a2060f6c89447358a761cd42b244af918614c40a6836106be12bc40088c7109e144c45888a906f60d6c3a5910290030d841af875b0dde231a257c16f0a62127c1b0835d0f2220049d384b1095e043c34d8ab712560cc4a0f892c956f0b3455b808d03860714374856329592ade555827111092aae0b788a0954b15049e44a898ba603ea52dc195041d0e5e1cb93529313553c99e49638cf205924a9c6ff113a2ae4572893115dd254620d816691c30854179827f04764674025802889c723844b542e39262138c171494d83224f724a4c5130869251e1af83610eb5250e1a29438927f117c1f5493dacf254ba49ac5510a5214ac54f49318676114c31492de925f18648dd49298a1610d2493c4ab094e3ff248dc1dd262d246639b87d8922f1374406885a91df3ff480284a71ffd005600a88ee80af005402b4367802a0d9a453c015114d1c9600a8724899b0054266436b802a0daa3f9c0150fe520d600a88348f7700543dd47c5802a1f12204c015081100ae00a802a8bc700542f14915802a3cea2d1c0150b45166e00a859a826300540984591802a16422a9c0150aa5136e00a84da89af005426b4479802a11e221ec0150879106e00a841a873300541cc4353802a0d4a457c015115d0b4600a82d0859300541644277802a09da12ac01504a9090600a8240845300541144227802a089a488c015290d04e600a81388427005410941f1802a07c20e7c015039d06e600a81b8833700540cd482d802a20b20c3c015030d05f600a817c82cb00540b24029802a00a2487c065262124360bd84fb2ae1242e28f95888ad3120c01d8568921314e48ea4823a896208c8a583d11d29241e0ee90aa9203437484581e1209523fe29c888691fb48e426848fb8a1a134247cc50d25fe388a47bc195260d23d66ff804f093123ce3a68d8291e31f54b4745ed8ca217b43294181833a0602477c0c9018e00a409895b291db083402282068f3b01bc02285b10ec107d613f943483d307a40fa879c80bb07dc02e456981da15a2474c6b705020b2a473c099082648b2119c233045e4c92472c0ed05660462470c97f1c4625da466c23d280a10b2041c08303a9231629f88c491931cfcae344cd8e6653ac35e86310c6a168c37240578e56133433e805685730c4c15c417b8a3605ea3d6c74b0f591abe37b86ae846b000c11a455d878615721cdc3c90735204e1e38812918b04bcaf5478980061e220dbc515036d101639684048267150409948bf863e566a149c34d052510ce28a84328bff147cb5543b985fa0ee220cc4190bfd22e630693d491670f7c95648af8de654322c8c6f30b2109561a282548b37166c19642b985a60ae223cc34508f122ae37a950e87730c2c1dc43998e660e62392c53f106a1c92453c53f06cf0c841a18366906f0a0433143678e6220dc1b3489f8a12227c4c947118e5a1c4244fc89f1331228e1378ab0913f055444e85452c1a05c244ec50d133522661a1873704bd1eae3d5854e90cf09fc090929e803b1bccb01401590ce227c00a801c8f030c9caa1401dabaa007447382710f01224e321825a911f50bc2b2488d8c7e1922440c53b1101222629d943a910f1d2c6de488385a60c548c2870091031ce46de487d8a1a257a439ccaf2aee50aa125c50d0a9d09267c5902505223f9a0bfc24b04923d120bdc45f2859008e1e493bc803b57540b4801d1105005618f801502fe05ec0118c512cd1219e13895d511051eb623186508f0309b448644e79d76139c82b449d825e1272394c53f2be513e6145921b246913c617882c6803b09b41388267121a24241a0801c899b1ae435981f12d590aee16982ba880b180c202872709d213d48e382f50be9101617882fd238e13b42fa436b86a61e02182c08903260812149c6390e51052eb4b8e431cb203847554103814a26da016c2932d5200b41a094e1042a0c74182959105b60d6408182a5054206440a5953f09e205ec20285a52a0e4a6c31284f909fe053c1b5440b89f213fc261436b933a25944c48c752a4a043c2668994852700b41a094e1042a0c748cf949f06d60a4c8ba819f0096090416d429386820c741ac810306d608dc1538215293e16a42018641052605a493f440384ba0af412b437590c2556a1b5c02d23160d0410a831d293e467c9449191047216b41b587ad0faa162a1b5c341063a085411c9191033a00b48c383752316556c201816f028a023c8cf94e1083602dc94485ad0bee527c1ac874d2a0e1d1c12094dd0c8e09dc2c583e30baa0dac264840b0dfe211e22984571439102e37f965b2d36154440e881f0fd6211c549840b1519211e8bc884702b6218e19a8bec880700b41a0831d233e085411c819d29c246448c583752ab6106c8c38295251216b4a4f810306b2218c15e94a10faa175437384030c8e0fa43a3874f0c320e3414484990dfe30cc6148a89183222ec40e84d08807100ca80486386820c7494483590c82162a1bac31d06824a241ac864105274a5403a858a82070854016831d0682040ca6496a9061d040e1a08215020645d418e802d05260c3c0a584f10092) (ReplayFast.packedGroup 6 0xbdc39294690e4d1aae193832d071259442d7870c8d4b16bc1c446998a3a061c385466d8d0a19b233ed1d5075e01dc67344f38d7a508c279867d25661a6431a863103e256f40b2467d8502518a2bcc6f3290a358c192867f09d613a430786030fbe0b4417d86630e4218d40f845778d0a1baa2b9c8c90c1e180c2b6c6bf0d6a0592098c21b0261101619087310e1d0d862f791c686bf18c420241598c3a1c4a004c159001222f21aec0892c26021401441678a8204e40b3400b8432085c86f400980160022176c685272d0026456845300110ba637484db247d015e1bd893e8013230c2938551103a1fc41748625001222dc02b88cb0e6603f202bc5270aa220743f882ed016e21c41b0835f0de249943e08891029a532c43f40098a4e154440e87f105d2189417680b710e200241ae849f099e22c402b82eb029a21fc6c888cb24ca372438c889111361a6c25581272342072c0e491d51a6d015e40f881d06c20d7c3ad88d70dde232c02b88c68a9b339c5528077013a106c067452f8a5614341989690889f115c66844418d361b9a1b3c34f0d9e1a921adc6bb0e6635ba174c35d06be149c22042e78de611b433e95c9246d073e31a80fc8013056445e800b0012073c450400982b222f4004852906660b9c43f8dad27f6207431287f104de09a44458891042a0d2c12e88ad016e114c17641cf839e053417441cf82b222f4004852911b1002600488b702b222f41b0835f119614fc1ad887f029a14ac0e788a106ce113c46387311c364e72227c8cb001222dc29f81cf11420d9c0ac88bd06b621fc295887686cf056445e85070a1a0d9c46341cf82b222f4465835b10fe002445b853f0a5e231c3969437112222b40ac88bd0a5e231c00488b7018a2154a28844b089e142445488a5039e22c2297c52b0eed0d6e456835b02b2114c45e435b801222dc0ac88bd09c220743f8835b09630d3c921435b816e22b4176c35d06be0ace29384428013002445082b305d305a443f42b38566056445e8525029a0ba446588d727410ba60a6800911420acc0ac88bd0a4a0d841ae835f0a9e4e7440e86ef0ffe231cb1387310d36002445083430566056445e85250e46189445684530a9900260ac88bd0a4a002415982e7119621dc46382ed11861cac70d42e78de20bb2004c2b302b222f443f800911960b9c3e687ef1b5900261598159117a0024463852506c20d742a7881d0ffe589c34d8d6f0e56230a173c87f0566056445e88cb0de20ccc174852f0d36226c0938347279e225c189835505b209a4442943d11210ace0ac88bd00171424458850b1152143446396b3118500262928579001600241b085730ada15dc1ae835f062a21dc137824b05ce207440f87f10ffe45f4b1384b10e0609a415981130f0a1e1c3c5883f1092216c30086ab08ae0d6cb3b80d9088618ba297c52f06c20d7435388051b9121de37782ec8eef05341af83610dde14343ad881f049515361ae835f0eee1102176c36106be05349ce42e98a4a0d841ae962711aa1d9c175887685cf0d841af854f05da207417482e70f810bb61b0835f0f560bac176939c86b70d6c1af850b08ae153246dc6392bc52366378836106be4e722a6c54d0819235e1b0835f0de214bc3e048d586c20d7448f415982b22aaa42ac33912251fb61f981648fd35a548f9453d8a724b9a257c21300520e1c24a432f8cde09020acc1590fda0cbc4a2816b0fd10cbe3a5832f08c2221c29e815910aa22942578451115923462558dd890ab05641ae88d711b6237c228911f228a4bbc74f88dc865f0564197893702d6253c46c845112651fb619785391186221c45447e992b21144471893312b11aa61d391f30afa003c1c6432f82d60cba287c38d08650cbe287853b0e7250dc0ac832f114a1154468887e8a1f232c28787ed0fd21d140db885502b20d743548455228a447c46a92ef1d3e237c46ed14f0956407242ac7e90a1e145442a47ed82d611243f493ef0fda235619988d191aa22b23f6c26f11a11fa60b5815906b60d841af88c70dde144c465887f114a053429b84550eb61fa43c887ed11b91aa64a588d712720ccc060844d0d5124ce19888d4925b174c941450f82d6143a46eccaf01b21032287c8cb0666143c46e8159127611544aa88d581821aa2287c8cb0a1e0d84378835f10fe053429b875b0f220dc4456432f865e0cc446a491f928e4faa48bc0110719244e06286a890ab14f43a28564909f0e0ca32480182761b3cb07415982d6056221bc27922b905660ac887e84bf199438185f717150566231815904be213c21b8800909f05644278437089212be2578331115a1aa61ae835f0a6a1aa2427c25f11951aa68f3941e84bf05643a2825f115205641968aab04de222a12fc25f095f0304456425f8a6e32bc3ca8769115a0d741af844d0885056625788c71556097c0ac87390a760cc4377814d06c20d7c354875b0f22507c45646a98a0e144c2b2845d1151056625788c704be2aac0aa83b10a8a0d6c49688cb02b2141c2898511115222c4456845d06f603042b28f5f09ea563c922415986621bbc0a6836106be1d6c0ac88750f22582ca0a4159862a1bbc0a6836106be1d6c48b815884bf14d429b895b0a6214dc29a83b10a8a15e42b9873912b2137440388550d52255c12f86bb069a32cc48f80bf1f01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cb694b9f82ba13225cbc50b14492e567118a18971f012c9434b8984d2272a5c3d3e904792e0e30b96ac96df59545c1852906664b7c38d845910e22dba5c1cb391436116426a914496f3115c3b642b98a522de20d8c1b105712dee138898496f3154456c8d7a919b02a4ae688cc96df219450c89d51c4628425b5c38307cd2d8617893b696a30544aaa4159864e19ec0ac4a9989aa2f8c2358a9896932a2c2358bde966b2cd45fa826917352d0e9029098967b301459cc26917512cd629491ad2d052ade55b80a700512cae84c82af21912c8e80c84c922860adc9749098963b14acb1a40d79dee3a4c06b8f6c96371324a03906919cd2c5e1419434962b17c4afb4b1184d229e2586cf0101c23a62585c19122e9067611f823d042e067c0ce81650272062c0b3847328852c1e5e08c0f0cd6300a582c34f0c0e184c41a872516031904a034afd8c6217d257ccc1f25d2127257bc4eb2691187e2fa81648c1b187c3068164956f2adc0144af58c7e192a467c6d10d92233a578c67f20d92bbe138826717212ba613c86d1002d2b96138826915892b7e001952295bb191c11f47b38142514c1fb856c8737513c1cd87b321c12b6619d8b6e95af062c0504ad588b2114c60e4ad388a6115c61746978c26135c26384730d2e1b824a8c34b12a12b3e23984c6959b50149b88492958f1bcc2a0846d2c1e2a9433a85050ba61b540c3954f07ee4cc2305d60f0c1648da55fce951ede035c77c4abba8d622e255cc46d0b4615b41c296c2956f062c99d460b8c3a182c2b649958d7e567438b494ba5d241a48d547f592961fd42e0899517f9198e2398662955704bc9a7452f90ca21b48bc87ef0a5d2a76285850918612a461348ba08f430c4c3d04937825a24da51fcc3d0b822e9a4f8c61d0d29277630b919c932b388c600494b98662e3c5b58b8712962e0a4adc3f90b1e161c36a4959842a08e24abc2fb28692556229845717ed253e2298457185925365d285c11875252e71191c10869251e236851b1ad524ee31c838e926f048c014493380ee00a23facbbd16d61fd45df45a194822464006874902360c84402866f0b42540c71a86e8923f05a408d4919801a1d1c08d49138482072c12d48dd85a218d448c48c79de203647b448b7837a579208dc00d02364fbc49d411b8236301c006826917563134415826f16c120ae39f86170e9258743cdc66f04511c56b0e82d08237046c49d46b9a9a605ec48696951255046e006811b0d72196c0b846b9865a1cfc45b83270e221ae232dd06d0f0216c41938615233a012c10a814f117a0d2c9b8801d1b46196c12086559172059208dca03126e280c08d83330e2a00341938617113620ac32a9677103a18948bc89130f0208548ce804b250e09741a5879a82370034463811b148a4ff40b848c7801a0c9c30b89130f0208548ce804b250e1ac452248b7916e2eb245ac0ed0232002695c80089137142c510487f8c3a182c0b2400d801a290a1a6cde50c720d3439993c10e461acc13b48778baa1b7208dc89b123d0036006816f1482244c006874b111205ac5228979145a030408d4849837e021410646b9981609a45d741d38dd221fc37592e12ba64f72006ca3f148224cc00681d302d2237435c8245116a114c51646b9adda0bd43a683410c721ae443b8aad109220ac77c41d3935e09944e3400d947e24cc18f800d2dda2902006c93302d2074c286831f2a0e251c463879710f600344e34947952229dc4988a9c926724cc0b8494588ca1932499c913126624ee501893784de26ba499ca0304e224cc49b8a3e9273080c0a449378a1a0c545168995148a114c47d833325be207c413862522fa1dacaf1887d2c120d544f886650bee0b4c6a089dc9267367c520491f965609a45a44913940609a44e34485905e45e440e852b0a161212471c86124fd23861c3849891bf1fbc268435d86ba51ca45ac979135e22d42ce8a448d731d340b496ed05ea0dcc31c93ff0d6233ec46f94eb11e6033435c96bb00225284a2094be91bf1d3443b846491bb148cb4d88d98e7650da2bdc3f10af5235e28685512382206245bc5c1187d074e45b81d291ab3d4c7a281eb1ef9212651080a5135d1db6295876d105d117622e8b8a902318bc424881091971bdc910479b92f2507c51647538ea61e6a006ca4524ca28b2004c00900191d4e004875290230024408457b801215ea3afc0090ebd1d5e0048756918f32bc5d792411881201618f88049187118c32948bd8696053c30c8323042a3564944949f101602a412094e110d122de05f80c1173d22c665788ad9c7203a2454c3e30ba65162452c563220519562688654914308541a5814f0dea150c6cf82930c723cdc18791ab0cbe4c9436c47f5a9f61fd4932482b88a6115c61546558aa214a462045c188a60b8a12fc25f0e011676004831b067a14342a892df103a207c8bc887122fa0dc46ec94cf0e0619542e0859d0bf620aa44dc26f1711225e30c923e912319940124097812e0c3a445c34b024e23a40e582cb110b09dc470487f929a1ba243bc63919f61ae435981b90c95216e120825c90ab069488788f48f6b09e43da483f86e605c2402c74d273d1f7e396872e8f0f0e0c1f5467d8ba619f22bcc72b0af11dde29f82f105ee1c9ca3587248e1714fc236851d0de61c2c8e3868705e2) (ReplayFast.packedGroup 6 0x279a305c60b0276281a305c13b04e627fc2298a010a12134440f917d1c4628243bf8a0b05c620ac4de427393a604ee09d8273088f114c5184441864e1c42139c54504e605c2173c6cf15b2248a139c14f02760b9c223827308820c9c28e81290c2e2334563871286c30d84457444188da4ad434d84410b371434526444189a22074438967d149d09ce223846d08820b9c2938541029e1bd42588801016e182c28e850507da09cc95a83930b36110c3fb87690ed620843d084d10a1627aa305c4b1016e009c223880108da110417385270276182c58282730726110c1f683ef02f62892305c7f70ed21dac41087a111f627da223c44105ce04ec223860b149e0b8c46689ca8c1704ec2a082e70882111c0a7802709620d3c9fe872d2bea51fc6b789f1239e47fcb0c84c5003a0e8c0c5452f8d9e0b32223d65509a2207c8be8a391c462932220c13b13c10ace1c982b285cf28c409dc02702761124229845705ce27644ba8a1d06261fd4519850d0a5e097c7118a2a85cf115c229844913b228742208a2b0fea59541738a32888318642a0814f08da2e2c1bd851b157651542d142e78cd6220c4f6826904e204a436189c3287a264209dc545027605c2123c3270252182a09dc02713b604ec283850b0a120564193824705c62e0c41589c4848f1dfc2a0814f147a0b9c51441598a0e15040a796552cb611b415a8abb132a091c2d1413b804e11044ed852709a2207441387f10ed61e844af877f027627e4171882b137504ee36183472a9e04ec3e5936b016e514c57b847307260e84a468159088e21fc0b283030c4a17d24afc4d1104e1dac3d0852712be2b9452889f706664b7c17186c3068e18944e682712872266a572c4d1104e1dac3d0881f22fa388c1348ae508da1f2c66889f895cb27bc4e286c3027650f4138899292bf20743f8895e93b7276c51982691056270a4edc35b19a228d2220c545088205c24afc4b1016e2b92220c541029e1104283850d0a1614244f189d713b60c9c173444193b211043bf89e505c620ac4dc444189a2207c8be881d0fe221c429389e304d2257c4dc86650696490c05b8ae508822792572c1290d76501c56cc4c90c4a0e4c22344418666110438c4a3f95262a7c1718a788273143450440278a8a009c0b84117817e2e12013c033029e1504013846d147e1124229967108b2146c30c8abb022e14141fa813918322ae64ca960e947f009c2368541029e00cc2a28ad9147e04a449692b5154a12c4aa785d3226a1d448f895c10032003c55c8ae4947f009c2368541029e04a449692b5154a1afc89a91f10032003c51f8ae58a8a1194056814a95b3053c30b851d064e2e0c39787130e5a04a44668ac69573146cb618505266e104455f4a3f8a362aec4cac6bf1571045e1c380a90859009e08b80271047114c22c8c18804f009c08b8a06804f009c46688229297142451c490f9cee03747a548cd864e0d2c32d878113ba2e3c9214027822e1a4c2a280272c622c1c8b19141121e1d42013c1170a8a233423280271711243e2328027096224b4afa947f021a18640d080a72c7600a2466c1170a8a243c411834b248624b406480c7129611d40148ba5119a1d42487c1292caa208c1a592431296132434d88cd2c86286a466cb050c721932411cb89022f045c1aac45308b2283a08bc545022e11941aa87f58e7e0cb2209d16904790d56b2a835b022e15142328355141614a42a8881d10e2009c30c87f508ea068405380a900520434411852902522b6438c869b099201c40a44355804e595430c835b06aa57442094027825218642a0834b248624b401381a101522542209c64b03a61894b3b8ae486ab0d6c1aa81290c32150401986450fea11d40d080a912a2104a411c49d0386569a3fac1290a824ad426286bf226a1aae8f88429ac4a0522209c0a30826029c054841f16a200a40868a3f09aa1384410877b02920204037808501d258fc5bd41a1a9e208f208bc35b0a82045c39f882b0d560cb43978e7b09d604a495a84c50d3644d44118b34822f045c0d08117025259541ad8a0b0a52154440e88710a82490c49684eb09f611d42148215129625445cf8c1f2bb21a6c4ca4429acaa282c2948551103e45f4a3f87f50c3210a49b4857d0d2f15fc95041a1acaa0d6c50585290aa2207c8be832b06964b7c3fa86251e71045e1ad8541022e04a41aa81a1248624b423a869712a2252c5d24697822e068492195d1121d06862a0811702521a5c1ad834b16de18943274117822e0d1caa7948d174e307a08bc1290a82045c496847308ea243c1a5895112962e7c26b864d119a09040d08b8726ed243e496847506b60d54094965502aa51fc0868b3d09aa40640a494ef03b209a4487869b1a060d8c5958b7e822f0d6c1aa812902aa490c1a5811709921b7c51f84d5203244ecb2990c92282051c9d68b431f8128fe51f8b38822f4ba424f8b3d09aa406484c90c91656045c3c587af259e44ea59ecb3d147f334451f43558252595450d91890a520cccb3b855104d2189440e882710e21dac38c83550d361324974849d16da0d2c8d54b6d96e20b4c5b649f1864e13ac239870f13e2471a496c1290a824ad449684c4921f406424f914309922c8c974811721321e2c3d7890e974f4ba424e92830b121afc09982848eff1cac3bf4ba5adc6)) (q (ReplayFast.packedGroup 6 0x2a4a46ad67307d122be0e9814b011a59c412388c6906f021404691f12c7a293c23f894c8db713ac2748af7226a1312102c0a9156e0cec102800303eb08bc36d4135826a07d23bcc1d3048e5a2a388c14703ea2ada370c6c9106d012618f812f02920124995928b0042064408641d3802e0c7c457959b03a5147e8dd8b8f0475074e4578017063e15149cf81d3065a0d6417e95130c2e1d2411f959710c2194c3748465252e4f620e9c8af002e0c7c1ac832b05fa0bec0b4939f11321ba426b86bf047e0344388889710c2477c0e9961127b21b820e9d65b0dd2135c32586250ca611240e988d4887f10fc074877922f2147a46ac17f25be10fc46a4711802e1514457831f02d21ba437584d722da16c406886530c960d6417e823f11ce1894224832b06020bfc9cf889908ca212c20f93350e2211b424a814713d510fe4f680bf087d27b654b80c314f527aeb6c967525be27ac58e8a8a8e231ba426b864b0c4a194c224965503a607440bf88d525be27ac1338711174629ec26a92ca93d730740618b9a82ff05fc96f8ac48dc31b84325823f047618fc025857f03551b8630384d70b461b82306c6f70c1a202a4edc3e3120e0fa223fc9db08fe12040a38fc493b743d40a384831f65241e02396989203240448381eb03ee40fa4a9d6a503a9241e483907a928f0e6c4c648af8e9a005a441c215063e4f8c8dd480181a21e9e0b480168f4b0854a9f808f008a547a388cb770f4e2ea2235ca7508d62dc236dc1510f490cee8e19297099105fe3b68a65067605fa367c6510bda18fa0bfc17f25bd101e97084068c03180472f80e11d65180606e80d91c99178e73781e71d21153611f85ad047110fe0608ba2886b0d7c41a81650c6a20a2173c0c3017e2a4a15cc319141109ce1d183e88343184c2bf857d11ee2bd20c7c3d9079a39fa013c3ef018a33da00bc18f004e1514367854502e2063c2368017004e0c8c0a78541034208546ac834b293e09043258711235506860d0843f031d068601382e7031f09cc50381a1031e009a0d0c0272a2609cc2a2843513b50676323945504ed005e0138017031f15142f1817082b315040948950802f009c00b81092cd609cc191854502b21d444a386851766596c4aa940f0dce064434d82b912a5056601380170a8a15340b8401793d6005c1398bff137a17046084017804e151400b818f02e218642588801115e05620c7c273033a27acb1880170c32009c21b83230a8a05c42588857016e24b444184b70e3e05642c9819f252651f40c7419d88a611645f7418f8c320fec143822309c220843bd818f2c72068473380a3083a2b8c2ab80e8831f44f40ea913f1d1e17a43008031031d005e2a289eb0db615140138171002e067215cc2b915dd27ae01395130e6609cc4edca0b2caa26f449889fe822f276c08b8a8293b703040618a72932b0f8c02383e892bf13ac9c6413d827a04d455b4923821255ca466c3e907ce191c9d5823d009a4a2a400c12915ee514c30c845f29fa10bc40091e30646490c55b82fd231922be22f8323033e0df4949947d07d5220e582812916362bdca2994fd08be10bc400c0a7019d1b1619193b2833b009c2a291e302e212c4a03947f250e18d40ce4017960a32840b8832309620d3c36286cb28fe536c9458303033e005a3e5c5d307d10676582834f0a820c8ca03863103391dfe430823e886b0d6c0b84273804e151413986cf0869056638f81588e5311b4261807b25cd1b3e28d846d0d9e05c221ac54502e2009c139846d0646053c2a08435042a35641a5949f0482097412c94db0e2309dc2ea85d7098510d61398435087f009cb35846d0a8a042409492b5154a10fc652854d0ea21c4439482791acd1ca62e986d52b82163c24c863f07b61942388d2b50ba615142329671125a47c489a8861157d153623692b502522a942e991e3064612c458286c528fe01dc949818b0a9a067c57e81648d9f053c2a08abb08da042409492b523ae4e3c0158aa4887f51c40469134886b15140b88273004e0b9e2368109087e04a495a8aa515120522139c54502e210d41398027117a2e2445e845315e20d6c17344358a8a05c421a82731cf6134440f917d004e0c8c0a786cf042a0d2c6ac949f04820974a6d85f70c2e582452646cf886a2e22305c271133510d62a28171004e09cc1ad95130bc6114c173c2e70b8210d22f1c34b042a478c094924308360414a9c8148889f272c417897c84e728c41398027089e2bc4b2a802715e2207c8be8323146609a4b048271138617dca098990889f151422781708a3f260441789ce889f009c1ad9513143a28d42278a32886b33444e642e784d2273a171c51f0bc509ce518802704e659545788e7a84e715140b8802704e6287445e82b384d2270a139c43506b628d2123ca1709aa28e20acc8b9106904ee29383ef0896110a013c13b05ce009c4ff896f140e03042938159103a45e41b881571416043c394415989a223ec2858a092bb627f2013c60b004e0b9c139813b140e149c229854108da091c3e58a0902b2279c47d8319103a207c43887f122fa1c0433282b513fa0fbc1ad8a0b05c60cdc3d389bd0e32189410a834b0d36097426180b70565182e09d89fe85cf04ec30589ff0a4e114c500896f0a1203043c784d1163a598c505881d066a043c29f87f105ce) (q (ReplayFast.packedGroup 6 0x7d600b80350682085418f823503ea04bc465843f043209dc1ab4219806a07d400b812f087e08d410a831f068200b40b481d3252a02bc6bb81c90e761d1c3228641046e596c11d82bf280a08644238af707d645cc0a3855128ca207440f917d149e56a42714219ace21e948f88219128d07d600b831f006a00b410a834102d2074c0fa847f016e0d5c3a386410c8e596c2c5807511c6463c11c88830406368c28f884707d20e4c8b98551103a10a445d8863163910a62148a928a3f0854b388de123e20e6a23fc017006a0d0410a81d3063e4a5405785d10c8a19048dd823b10c2012c42c955b14b60764423849f040a11fc1d883eb0bce5a2c90c953c88ff47c41c6839b8736285a21fc1cb02cd10a654784d1103a1fc409d8a8c86af085418f851e846f0d0410a831f061e1904405423580860ab40e8c5f71a25020e14081cb110901260618a60806b020c22480350092074c00b831f0a8a0d5c214816901a21cec3a3845f2cb6074404083df028e051411a84c901461a6c49a843f103a21c46ec8a3e83a3117c18f8e6d031232940e888cd2a5a04bca389404810720040e98447002e05a421487470e7600d40e98219028e020cab9819facaa064a041c017009200d41ab8429043205140a3831f046a067c11b8082833f572c10b803501164a14051801702d21cec02481d3063e202c945830f033e151c23f84c90cbe19341f191a52a6e501223fc08b01020e841ee864d0c7e15fc0d588eb093211fc4a6843e846b021c04582ad0a46162411c823f00064f8411a949f052a171c0ce80a12d0a4eaa2c4c30301f2062a2a3c62b219110a600b873b0092074c2144523810e022c27d847515ae1fca227c50b113e297a214cb0916421704561423388e6108a01ac0172a4e00d2065c581234d00d60248035002e1d1c39d816903a610a4224859b046500d60e9882303a607d400b8049006a05a4227814506ae00cc041964f008a2e0426480cb0a463ce42e6863f0b1e15fc36a8ae90355148e0248035002e074c0b4844f010601140478019028a593c0a395cb232a231c0e38246889f1d1c21441f58e76005a01ac0330092074c00b831f0a8a0d5c227844908ca18643a38645117205a40fa8e6d0312169401a80a9014e24dc0cf423384ce28fc0e1cba10f1e070a0cfcca503a208cc2644035847e0c0c0e8812f059600d40a488cf27da067c2d9962529be5b0a227c0170092074c3a381690852208c10cc219121d10a60fa827388a61164579421983fa081674880dd1ed507d644e8ac30eda298a0e1ca9f0eda2ed2024c0172a4e01220b3c6d1059904f623986d4815b06441b29190809304f4056804908da005c0e987470c3257340428145028e081455b833b271e1b14a1a95fd2bdd04f60568049027a02340a2846d0112051c0b384e90229059e18293c8827b02b4024801703a61cec236808d011202140a28147067657f41c684950932071c57b85d32b8103a60368071279102b6024801706ae0c7c05680e90c32296cae6813d03861b4410c823f014e0524a3c821281d30124056851b08da005c0e9874714b603a4139820d264e470c0b3841d014e24dc24992a50991059e056801704e6112430c80e90e8e0d5c18f823f042e059c0fa42838b822a820fac1d303e909ce00b81d3009202b4074874706ae052c0538167126e05241098273104607d64e5859b0eda25f2056c017015a1cec3a3954f03a6596c423819393961db451f40ad8092005c0e980ad0e761d1c52d820d264e470c1f4844903264f242648aa50a461a6cb2d8551103a21c44be876d0505064e8e1846d03ae01e426191df09d216240a08691092d02b62a28465002e00cc056814a81d3064c1074049809207d40748205825e02242a340e983ea0124074801706ae04bc30c864514b6573410688b90386071430f41f5840a02340748449002e074c0b4824703e9081602480e9002e0d5c18f9327041a1864ae6820515ba085c49b84290675012607480170a8a113c6aa812f06ae0c7c2328a5b119a012456e83a104330c0c10c82cb0c3f1b240b2446b88e61b82227c0e90a8a355400b831f089e59cc466444f8ee203a2141cdd9176908be0eb84c483870b34165827f03862ada0fac4e1103a45e422740ad90c20834056858923bd02b61ab831f2bb2083c9939285015a08bc010961e81d3005c1ab81d3063e1cec07486192b9a11ac0538937050607d42a3c0850e2107d600b86192b9a11ac053893710160d5c18f81490a8e4ca408681f5041d151e0e988230ef10a0e30c95cd014e24dc102808d010a051c55b9435050619349549548840b5734053893702920814993962488d7052c11e842d011a45a2074c0170e8e1cec1ab81d3063e30cc45780a302d203a409780490102010404695cb250a00cc10b8099119659c449a843f103a14a4438830509921a6c36893250e2e09dcafe86250c3d0c169749135059901260248237041d03a6457801710c205a4051874718661cec1ab81d3063e0c140408041011a05140a395cb250a00cc9f4833b0042085cafe830f258a59c449a88210ef603a423584c90a8e5862235c33b011a44d495488372c7e2c8c5be4305915e0c1446a846a860b218419d8149060a58e442e446b802e05a43a38c330e76074c08796712d1624d454c881d169211ac8bc95871262) (ReplayFast.packedGroup 6 0x273ca9289ba9407030c3ae48eb8a122712473c2fb2a61030e06188e702d226f2061c1690186239c5e080c3140623ac47393150732215cafe8267159123ae06188e702d223aa501c0c311ce05a41328b3293e3075489f90c922763f042dc805c93db440c8ac9075258644a2476c20711da5882475cbbf0b822f0a061c16911ce23ac06149eb84ce262a475c8eb140d25260cc965c90f330242698bf28187239c061462996564062061c16901850bb62678a388187281c4828a0b1412277400b83471406279c6e4887b0fde030c4a489fc81870d1c4f38dc910f21da435389ff0c52114c061841f0a5a280417689fa93bb09944d2495782ba416a4a6ca2d099e28aa10bc2172675239e13488e71395251e28689e2926b294447d8a3491cf24c447382692a2626e2498c26904de267a497c9b71b92268a473c2691372239c1a3843f11d627344e78271125d0d1e191814f068e09e41b494f529ee089a497c50d130a4ca44dd89bf0d4e1164b2148e7925e0e6498a87332962239c551492f925e2cc41378cd108a62ca2497c26f165d23ae1cc873329d9239e0cc93dc91bb1cec31c8d8283db1b3436381b903d9236639986390ca112be28d84ae91af16a432547ed82424bb20f6c42d243e0e143f641df83be39ac83c81ed2079233e0c788ce83f3004c007813e83bf077c0f081f91ce9077e85481df1d35063e46b818f106d235e1e383d307aa3a0a46ace912ca60f0474348cfad423a3a466c051071922fe2e68164916f1b5cae085d3154922be28e867505cd1a6641091f089e30bcc278427f84fe04049fb436b8e5a0d7c6b780b50b9a1a620bcc72d06be0dac0bc462b867a45e44388caf2b0e02dc08794492a2e18aa442c88502c9227e216842f070e0fd4014461b8c360b8a315c3450c55227617d830304fa100a40bc21b0aa51c961af8cfb286e13a40be45a18052084c2d0470b8e7e205a21ac73f0ef1061e1af872d0e1610d439288350cea59620bcc35f0e5a1a640c3860f02f207c23dfc0ff020a00a2385c46d0e1505e61a9939282ef05dc0bc87be912f0db47724885868a06f411395e49107145424b47c58f8a4e9a434c6130ca5218e0c28ec89047208c1d3485d83e2471a15dc6a70575216618f953a909f158c8654137898a1324239928d026d20de878913b079e3a4230ec3270c3a23da411c7b1104107eeb44855703f520862e792e904b508c611883648e5f1434b04436b8afa18d41b5466f843600a22bbc35f0e5e1d24b0e857709d219ba40bc67f1ac6183c30182270dc51de63bc95b89003185c32947c58f2e21ecab047b980960b6a337c66f0e4218d40b2434d8e6618e41a694eb23d11e9e10d870c8f3b0c0c17a82a48eff1cfc40b413193a226e4af18986802b06f447680151aee04c4ada477b9b9225b23bcc8c90c1e180c1134771971a30449328bfe8a4f14942938c408e171474a36870a8ebf1894325472b8b5616bcb5e471588ae235a389c6372ac51c460de820a8e1b0d1493946ed8c6e1942370c1cd04b518ae0de93331aed14fe29f88d88b4b1694b2d45df8d861eda2d2d60d1cf5130e05289668347149c2948a9682171a3408581a2845f08bc26145a18a3a213a225c03d26f105fe225817e8b17184c32644358e5a10d214cc29915bd15de39587148ae7161c46e4547868a22da291c3dd2241147e3a6889689f3133c37644f38e961baa0f4c7330aed00c601881e888ff080c3ce42b986260ae2227c32713b910fe00b85a0839f1ccc0e7443b8e5a13ca214c2151aed10861a287c480471664011441f899e10ea205c1f709f10eae1a58868875316a43dc439b83ee0eaa1abc1f707510b9e19386170e250af64dd87a113710a161328b4c846f15ccb564219ad022e420e9d4bb0d0605920e8c3f72d1907266f483e6832b010c0e896a88327011c1c8401f9f9207ac7ce401ba32a378411d4017803e005c00d88be803f005c0b480d1003e072400b801b03260c7c0458087028a051c55b895706b1064e3d380d1003e18643d3819500360cb40e98017063e1804057841f083a064c23684952d864fb48b64193815e1124b2a9507032507d614784831771067e0f585de832b006c00f81d3002e07240b480d1063e0d6417e9467068602340b4832d0c0202bc0538421089224dc8b68149032a06440cf82b504264a94a7e41c9802e0c7c00d801f065a074c0b483590686208c2cd8192817b05140a39435156d007e0e9894f002e006c0e9801f285205a4a8180bc83871194328413d827a13220d0c2e71742030453c417f8a4e4f1200fc801002e0c7c00d939f03a6007c1ac81450686070c0e484c8803f005c18f801b273e074c00f940102d218941ac8e6d2a0e0cac22780af089205fa00fc31f273e0d6417e8343038633fc0d081f5041a072400f41f58ba20af43bf91de839322cc2e786ce838746942e692f2817b28fc61c876d038502beaf080e701be397a041c0bd01721d7a01ad1c70e1a1474a2d401b802e00d410a834102d207d44978aad03ea005c01a892f063e085430c823b03a6006c01681690682094c322927f2a7e01dc10694052b1e39b4139839a803700b41a08215063e4a5405785d10c1a24bc30c80a9014e08ec10c81ab0b02006c0e4808301aa0c3a00dd55b0faa006c142928d08160c3a10cc215235206fc12095df156d)))) (q (q (ReplayFast.packedGroup 6 0xc92144c8472289004e2ec819b02d20d2c00982e30b6e542c1448145028e0a9c10186e70f3a096412b86371e32106a144c6eb2a160b8c1a5814f041a2124a3a86e7041e21dc001865d051221e614c821b0f7d0a2608d834b029e0524a6a938f02be154ca30889b0c8a4cdc1f482892c82208e2678941182a2fc4610881788a633422dbc5d900260b8c2db8647828e0a9c02285f88b6f17644ae816900260b8c08d85b70c8e134c2678879102e09c45f848178bf2117cac986778faa0fa2323c19b0bb22574b2a801305c6149c0b4811b0a9e39e421545f983521b7437345b780260414546834b02925354a79442b903a21c454b8ab51b922a9a009c5d9033605a434280131586046c21584d3099e2844046820f032e17e2215c5d900261a143398683033619dc0a28085011a051c0448033230610ac1b28207048229b2215c1d90d0a1a0c1a5814f048a0a1c14d91eb07fe080c18785b7043602ac01480f909d613eca6f842b0c8e4364813924b214919de2ec80130d0a066c2e3c5c7041e17e61a5814f00060a6c8f5829f061e205c0a445c78ce61a0c1a581050ced004e0cd85d90d0a595433281691046046c00984cf0b8e207440f887122fa17e443e8a008bf32f946e48c4a8b8f13445fe826f16b1004e0b4819b0bb21a14b2a88230a4e004c34181a90ce619941a5854f0bf239e40a2814706ca2abc2e38241011e53bca2345c782d2066c34186730d0a199408d85272caa153c2fc8e79010e0ec40d483650d5e207c8be834b029e1b7c533824113e22a9406385c706221c045384aa5869654622fcc81f22fa2a5c554887d1565004e0b485d91046046c342801309a6133c508808b06fd004e082800f002600442ec882302d22a940ae94d50fe601148f98aad0bf22abe86c907503ee45622fcc11b0dbe139c53383550bf12ab654b8982954b04141a58aa5008a0d94a8c4aa5820a05241a59687009624161b294f290f32a5c5574823869604a49218689020a0aa40a4892d1996011c27584fb29be10ac32384db0dd1176654d819b02d20d2c2ec950b0d121a2e36b849b296e493c4b0895703321a2c42480288d13478c0ac45d995360d2c2ec868d0cf21a244ab868b0e1b52dc2a98029010a51c2345c21b10b51a26084834b011219de0cb94d506ca216a24dc5270236595424d460982125342139c2730a8a1d4430445d9833605a4b2a963d0bb2046c293849b9542126c2a746098c1209c443c46098e1a45622ecc34b0a8204a492191e3018e03240ac87bf064b0aa4941813c8553022c0a4419b8de60c941548279024e50649df929f0436072c3df819a8807149473d8551103a21c44f78dc9155a2c4a154c90505510b8e2a0812923c6254408295a3054d0aa654d8ac30dae0b8c423816915362b0c36b82a915421762154c34b2b0a1a2c154924f1ba2183c4ab83030805176654d8ac309c205a408d849b954a293a171c3252aa2126c30a86890cee090422f8609104617641714ac386961504094924323c62544082808929a92a7e54f8954957709c45034ab7903a21c45568dc904e22f62556c27114152a9640e88711b9227d2533c45f1046299a550c11b2c56133c1378b5c953f115c229826f16a52a6e0b48a9904da09c45a64a9995622a5e137898a884340748a784ab228901fe0a3807f0f7d09561208279084209540dc83b927a1248651e952513dd1c360f981ff20ea179474c407f839a01fa30dca43274e27da2aec7d51241155e2ea84c8893715f42bf861a854709e43868003054511e621086830ce611e41dc81b904824f420fdd68903f6155c2ae849a8a4f14a4293495792ae106a54ad1ef26592a4e1df912087ff19cc14d83fe951f13aca044a8d86060bd4ac54a8b90ee1ba2543c26d168d0ffe8f583fe9507117c37681b9247d19be337955a94f3406425691128dc318dc3704a7188a628ca536c1c1037229c24a4c30312920ee2344c3250c2a5544344867712c70904326410bab16042c4b14a6780c6139a0cdc34b029e49b40cd82a4827b04f42624a21863a566a44dc21b26751f1623695808dbb16042be86dc8f3f18943e240fd8f3e03f44dc80c3001a5ac4448c89b12f22de4510479f8f3e030c4dc8485002e09944b3479f937229b407e879f14ce5ac444888e70a56538c8bc8797103a21ec49a926514612246b5880172caa29e429594e30eda1e44229917d135628cc44896ba94f35ac453c4a7b850a4f6253cd655088f111c3b64a6d81fa26e40618a6c94e34f440b24a6d94e2005c44c826514d929c63cf8a9f0b822a4a536ca6d0b8229c2533ca1d05be28a2142d1c3045d03f608d8a79050a299c4dc843f01fa29ec13189aa94f70b7c13189b694f30a144dc8a6701fa27fc16f8a0a850b26e4134828494e72ffc16f8c10850b26e421f828494cf046c0618a73018626e45338a830b822a1c07ec73301f929ce539811a94eb14344bf428385062a52539ca8514cf005c5334a5b8a1a142454d49b99372189e4e580c31406189c52d8a7312d1239e18e88e72c2129ce28689cf0f1e270a52dc9cd147f19fcb5d46279406272c39b86268bfb2734b0689c48bf704140a4457b8a1a1e3c2958715067a053437784cf08d2016c6bf88d3273a17f42fd869d0d4602e42bd4a2d818629a20e7c7330d7a1ba207ec1cf1a4203f431881d29377) (q (ReplayFast.packedGroup 6 0x174084814100f203dc7364079801a0bb473c405d9a0a0d040a48079025a478c02e94d10d1a19e4120810529e619bc12d821d0f8a1f545b580a0820b463c0d4818880bb017473640f78faa1324aab954b0b0252e2075c1d51dea2ac203fc7d50aae4c8202ec07f26420c0c31b805c80f307e4ab382fb04f601e2015c2790a8a004c68280f7028203ac9a7929f09fa13dc18686f706161be401981cb2df213141518165005616a41f5952b08be02c440d898281ef09e4a0c83450026503c9cd8149294e559c6ff80d5025e463c93680f70cf2244c08540f7801a58f48ea83e7020a03dc73c410583f60f9c4c640eb84f2506407587be80f307e409f95672c7601e49b140ff8a8a004c682951d01e31514009817080ff559c03f82a481d7054c3d3407fac7a003c990405da95609742be963d231e1a7a009c05d1b3e004a02ec01300fe05a42a2940d27fa004c03f947d018e1efc07583670d120224022805c81d7004c03f947d018e1efc0188a9b2abe0224a4c855308361c3478691cb0db21e7479b40a18c46251203fc0130062028403f80eb19ce0504078871310de1ac431d879c81e3004c0758ce7028201fc01880a129320d2c83294f30f3a195c21e825a81d7031c06487bf29a9028613c81272832339ca6a80c70f7d018e137898280bb0d9462740318a860a4a009c01304f20a1c093929f03960da434d95090556066c0b481550062051cac182f500c62d9c4ae811b0a4e595402e82a71bfe01142f28b8128b21bac2c983b1089219142a883ab103a03ac07c88710ffe119c05084cf01e2590c51e40f1950e2b9a050d6270966019c089878b10761ef40508a0b04e209bc55a40a18e2e59f42e182dd0bba433a02ec19b050e004c13c950902d200c4031895d2caa049c94f8b671aba149c08d94192b060c440a381cb06d2053c33286df08fe028404783b100ba133c23c89db0892154440f917d0e0228ea02ed0d9225241d48ac8fd10b7a0172050c047011603dc86c907522b207dc4f6406384f25424ac182f905ea051c093929f03960da42a2875100c60a9c02285e50d124d7a031c14704f2049c94f81cb06d20d2c0a7865726f6262434482a92506094c02381c711ae03c2018c01306d209e4093929f2a1250640cd81690696053c0188b6711d225746ae814901fe04143df89510836086c27a84f70532028403180b102360954164935d0b6a10740e684d3104507360e683552ca507364fd826f134d00c60098279024e4a7c0e5950906d2066c0b485450ea201fc0a48d5d0da64dec08481050b022a840d490d91d32409c8b1907500620ec49b496d882bf55bc32540f789a60982031c29d0485004e031819b002605a41a5814f0a8a03dc0a2808d028e0224019868902be073442f9511054e1e7429082030dce095c12c81630c6e2c543198914839b05a40cd80132cb603dc0a28063011a0224344815f010a47cc293811b0a8a11941a5814f0d061a140c996710aa2207c8be81cd2da64514130c4cf1421073634286730d06199401981d9050e1b7c120864d0bee1f6c37e83ff1282139c89d90ef2586444a0afc11b0a8a11943a886d704e503de031801301ee057c375834b029e2124107887901620d2ca6a879d04ba19140a5415f82d2018ca85868903360d2c34540f780c6066c07b86850b8d03de0cd8013016205a42a2875100fe03dc0848aa1161903de009819b02d215143a880b129aa180203fc1290bf61a22031c26100260a24031864700c60984375806300260984144895d0162066c0b4807f01fe04140a0841b12a217e427a94c501421efc2fc85450a4e046c1a586e70dba0e4407b84652ce2596c2018551099e5b3421540f787d60f9c32283a5295501fe1a594d502921e74a79406380260984144816912ba066c2a286830ce601fc0a389070bca018c07b8465268a5b4c08d86e910ee38d4480928f05c503deb2d852702361ba443b88a912021124215855080c7098403f81470d0617941b2895d0026241c0a2816903360a2408d85270ce60d2c36f824101ee021caad8063152a276a031d65b08920f7c201855109ce133c031842a81ef149c08d854508ca4d1427396712cb6100c2a882e3099e10ac25281f7227501fe13086730d06004c144852702d2046c0cd965b0696053c07b80ff020a050414e8297053e106c4a8926d09ee0594187821b0f7e01fc0e683a52b2610ac947855081ef098434185450336004c4ae82890a420d2c0a794d502921abc0af80f7052a2412171c403099e27c214ac34b029e0a6c14a81a924da38ca144c34b0a8a127c094924305c61a2408294d50552011c022846506ca0a24b38914521ee07547e385a70ee60f348a542898dbe13248f78f9484e759c42104261833605a413082730d12182424d4273820a0a9c02288f5029204a424d4261833605a42a2875104e61a241308109028e0a7c55096bf1531098600982730d12066c0b485450ea202c41a5832505122a84346867912ae06a4120836504c216dca8a87db0c9116de3ea83e90cb90c9600982730d12066c0b4811b0a4e16da139c19b02d215143a8801301620d2c082832502361b5c29385d905122a843468787028a022c13984208f0f53543c3865d8a8a1d441398abe8bb3066c0b485b7acb611242a88ab715310c962a0812924860aa4496846d2c7a) (ReplayFast.packedGroup 6 0x5acc66889b480bb143429284d30dd601742a5419982d206642298260833306640e6421d940e084606a89f483331494108850d04de154440e887101e258b400a81988423018cb598288840709bc50541e9936e28d4514840f14a106fe109957082af406c8a184a9223903f651288191365018e03181bf02ae018e0b4962d02d2004c07e89d300c614244ff81e909a103f607e806304de0d6c4d9418982d2269207ec1692c5a03f403181690026062408d84f903d3207c8be8e2327fa28220c4c16913a503f61a8962d06a2046c27c881f22fa018c07e8e2304de4ff44da40fd802603f2031c063031206fe0b48a008313018c0abc26f1359018e0ab806302d227744de41579262018e0b48157023604a40c48063037e073e3618a06837f2694a1e819984da262a031c16902ae046c0c48509025209bc4db89ab08a6590c031869b28790626009850902d206240aa819913ce46fc4ff833709a2114cb62881f0d3645f45038e2314121cfc37441998a1209bc4d189ab11fa1e820cbc4531469055e0b4834b02aa004c24f84f9103a207c438917d02ae049c0c48e23032e46fc4d289ff1412114c20f869b140e50f416682cb13163574179818509ce1cfc0d3419782d213e440e88710216055a0c4c0fd13a5055e497826f01e1042e00a806281fb09bc4d040f1941637244f340d59b921f1c3d0407988a62762015c5e5054d00961dc85f480270a1c00980c3005603c4012850700f252140f48a5a80f30094286850701e200ac14380130186189c0c48282804b009407880d4804b00ac4738287002603f401284cf01e2030c4bb4025850e004c07e85250a9e207c8be8079021603c401580c30e9a25fc01281138cca1baa085c0f1050e004c061896681e3044c14380130c4e00ac07e80f10a1a59540e381090d0a1bac08582630271042e39b866d02ae2942078c0f1050e004c132862681e300ac07881cf050e004c0788a0304f20a1c015801301fa0c74b08810b067e09e440e902f136d03c614380130c4e00ac07e80f103d20ce4b1784cf01422d62078c2870026030c2a28171050e004c313802b01fa239c078962e822700ac089850703131cfc2ed411380f200ac14380130c4e0ce407e849f0efe15e40cb870b0d3624842678d87037e04444f340f1893e08441014079947e00ae01582870026030c4be402b80560a1c00986270b36111a015c2870026189c132802b050e004c3138269169900ae35082870026030c4be828700f2595401540d5850e004c5164079850e004c061897d00f20a1c00980fd093e189c06a82692c55035614380130c4e099406a8509050e004c31383390485035614380132c5e189a03cc0792d6239ea03cc2870057004c31380fd093e0624b1740138026151441f811301e2004c2a28c69002615140b8807904fa0034015821d01aa143452887b502af54944fb40d5843a0c7403c827d001a0a7c4d9802b0a56035408485510892055c4328a4d299e0c6c0cc4157821245e414b8157274e2fb213ec0130a8a05c403c859b063a035414f89b3005614ac084855108920a8c18d82c710ca533c0ccc7030cca17dc4b082a5033209f44b142c7843a00ac06a8109052e2b4cab98ad4854701e4526429f936600ac03c852b103a207c8bc917d053e00349d3815717b200ac03c80d50212087414b82a3005601e406a8109063a087414b8a51299e1994b5b89f8853f20744d9802b00f2035408480130a8a05c410e8297053e0a8e2868a50853f0354236881f22fa207401580790212087414b8a511032533c332938f14510a5e1a0831d10e245e445d887303820a5a0abc279068a06f4b099419058e586c014810f043656bc0ab4297929219e43ce427b89a6285a139c733286d090e9658b588423133ca928b3e84072d7c2678b62837f14ac2a78363103a29142c189f8832f1cfc33f86e281ab01e406a418985da290206ac0130a8a035441f820281ab08440c482432caa091c176808d001a478c13d820d041e06fc0cb8029043603541398a3081ab091c046820d037e083c06a94c1063a0d0414c949f0292216c518810f016e114cb31427b84220bb400682432caa14fc5189637140d0846121965504f626b426789af04220a564db878f135509ee121827b2caa24eca0e894d001a133c0cd427b84860dcc13d428984de282213dd65504c209ceb1b878f1415098613789fe84ab1b0c5554211a9761aec108838e8487044c078c37301e10846a61843c8407595401582030682044c295854f103a26cc10e8a4f149a1ed418d821113e9087639d8a20840726cc0e6c26f140d00ae03c802a835309b44b2410b89f226b2015c1890212042c0d4852b01e200aca688665039a0034526850d0e2a533c43687ef09a2154422c8a0f124628720e6c59b149a533c432858313e906a608581890212004ca68866514ea25fca67886d11be25d2085c1a901e200ac08541c78a1a26d2085c59b021506a6009896683130624078802b2caa28c4050833513e9066e050833513dd042e5a0833501422d6a015c31d021600aa0c4c01314de09b4531413fa59628ca089c01312f9042e13c9582820b533c4b3406384e2018a07fc4c32c9629aa07bca8504de29ba050c45301822c72015c02b00f315140098d052a7605c202ec665290500ae078802b0a8a004c68280ff1332))) (q (ReplayFast.packedGroup 6 0x23ec5184247848e2934087c10f02165aec123874d0026101c2d885a90cca1edc34d850906a2016413e831b0e022194435886d10e21ff43f78283001a226414480b1052e376449a4297ac963c244b942838a12133c23490d922b241d41ab848684fb042c123850900b209f4006889912fe0a0c52842898e9a0ba213ec247099e09f2141c78f1465091e0858509048e0a0cb588747064228945bc959b13950a0e08585090f6e1a6c08583212dda5ac4a838289017e2de414142899382273c22b96ce85073f64514427f864254ea123c10f00b2042cb5880b10e8e091c4be84cf02161d1cb5880b100b2592c19087b72d765bb476c86571e0e09fc2ef86bf03e25ad427584e9050a4f6476981eb12c909fe02c889114ed091eb258f008487004c4b5422b8f1e28c2087c10f048e043c50b810f04561164121852b01fa23e4526424380b225f2115c10b04565ac405896b10e8e28340528f008457042c08787472d6208ac0589217112e2892115d6b10e8e1cac1c4410f80b208ac26a84cf02161424121800d1132286c4b8878f04fe0a0c8bc88712b0e20bc6ec942b021e1a6c31284c925d223cc5c9428390ca2e5213fc0131789090e08580590456135428483212d6254ec4b889bf2ce21db2115c10b0e9a08ac13f800d21b22264284835100b2004c14482930a56153c40e881f22fa388c50c8a512c5e27341218db10c56047a121c99b04860a0a149d1bf0eca25fa144c9e313aa22544b589e508b2073a141c18520e909fe115827d89f2207c8be881d22f2142402c801309c64e9c13e8189023e58bc4e6941d2b52294213ec4f9103a45e49d3850913c622544e8831b2c5e15ec4dc941d13c908ae085874d2d6202c413e8f010e9a1ba4970822b0d7e07c48af427d82160c84a9d874d0a120d4402c939f0ede5a6c2a7881d10e20984b1789bb138d09868df877b12f109664dc896b16f2275a121cde9209e443c9d781490dce13040fd4237846e08ac65f42378bc241c2110d08f21f24b3c80442039476133c52141ed8b921c020f4c0b70c4a45920e7c52b0eda1672094c529025107362678c30837f11642a841b38bd618bc1f8884c835b06f4ad640b3807a05cc3a980b2831315bc27c412986661eaa092c33d06722e42090c12104fd047e4fb8e2313dd032643a8791103e03242a7410b80b21d7207ec01313c103d60a9810a81e745e443880c991a2561a04bce23136901d6a0e89c480c704340a880f280b305a4b168075153e01642a18d9f01ea03240318013012e04a4462846d098a24b408f808d07be01fc9d789531331025e02c80f500c6031c04b80fd011602343f9855329d209fc1818c4e81fb032407e409780b2367c31c8543052603d40648063018e084c03a809700260ca41a7811f024a52644558303057e0962092d2a52cbe126208fc0f50192018c07ec0c70426535207ac075012e004c1948059069e150c37a80630a8a12c4a068ce7123e049c0a082931b3e3c94a4c92a5043612642a983832ce2151423285252cb602c42a8881f22fa03d407e8a1881eb134cac64097a7fa016203ac16900c6016403a81bf096101d602c806300ea112422c8453040630641bd86b911522c046b74075802606241948059069e150c37a8063029e049410180970cfa03d467395f528fe4a9c0f486cd0d8e07b40dc845f023e08dca6f81472d86042c5ab80751bba39b40fd8afa823f016403180131bd20e141a98c37043e033c6ee8b2481eb004c031805903120ca4092809704060d3c2a186f5029e1514093811f01ea524caba949903d20c3ca068221002206b4075c20b1649025e101851b069e150c37a8d6f280e19143188641012e339cafa947f254e227c216877528fa01d46f496a5041203aa092c01303120ca402c834f0a861bd4031803104e621bc0e68ce7018e032410981cf25464a940d9949906ba1ae411b8ccb29a9025e28d814f024e049408f810b113e56c404b4237a9be475a101c3990e6656820f4d5752c3250920e7c51b092e1264238838712a107360a78127024a03d4a4c830f254a086c10988e10aa5062602c818900c5041e0a08107020225420c4c61506d5042e28d850507ea12ba02cc16900c6042c08d854102524b9c02c8189039a2a7cb2d869b2c86073cb2196c5066e279a0e6c0630216046c02c8237039906fe0df846d0a8204a4262851b125a01dc067837b08be52ba0dfc46d0a8204a4262834b248624b403b80c7037d06260b480590216046c031818903d207362a0812925ce11b4262814f0de6147499a81cd2a9e09fc4968077013a16820e6c54102524b9c0a7846d098a147437993350ba602c445b86d5092e124c2c0858f020e0e3454483f907b602740a5418980b207a4085811b046e018a02cc16900c6042c0c4851b0026046c2a0812908da131497381cd2a9e09fc496807706f655c415a84af00b2164495283f52bd90736031810b0236150409492e708da13140c4851b029e22dc02a82b52d864cd44969135266e10440a54189923e146c0a78541025211b40c4419983721ae20c4cab90c0a0fcc428410b8312211c0cc89b702d2004c4d089a501aa268c085962c833305a40e6816903121494031819905121c5413789fc8333232439f869b0ef2080c13789fd13ce142cb634189833226dc0c484531355062603181891366) (q (ReplayFast.packedGroup 6 0x1db441781b10f2e21ec29583390e36189405a844900b210fc30c81b30c9e1d3417641b384d228020d8c031147905fe26782288217062411440b5820e0034a92833d186614ac4178485021658bc8bc8059099e20745f08269100a02d204bc545012e0496b588170812f041c018854500b205fc04b8125139505fe73d8107090a5a9cb1741258e7e07240b8410b890a02fc0e68a9d11a5030e19e86f10a56053428484cf08d21e3c6bf88d327f64e7435180b9036502864dc89cd03122712018c0310142004c19180170456228406140a180620284061854304e62782050c03100b202841a689e0814300c44dc8059021609a40188219027229f419c80a1177d042e018872d02161f7c19681250a0e0962018c22b0062086402c873307324c546cf810b1ade215c15c95fd02fe06c402c843f031214342928287037e090c3e487cd22fa1fbc2a8883d11f61124423825f141d090e13482bc837f09a44e241b18d360164018810b13ee266c0d889cc82ff00c41cc80591b3e4c5442b95fd043227ac4de40b5820e046c27c855108ae2fe2018c243016a01642208030816b0864503822b00b20864083811b0a4a252c0188287064e1cb49fe894f1ade02d42a881bf0c4a2074ae28a310fe202dc134817f1739090e02c80310a3a1f7a115c2190eb9041e00b80588063090c526821900b2005c08d85250a1a08ac0188a2508ae1544413876b0f4227d446d80a984e22662018c22b0486293410c8059002e046c0c483190a1a28e451888fb2c6e207c413897d22fa1dac2a180310e061c043d085f70cca27d49e1812702420d4c0838951070a02a4abf4243971208ae10c8a06845310fc02c42198e760d0caf88058842f0304456955c83db1bac37492e10d02136c11441d780ae05ec48680871255072640288012be20bf40e48074839f1bac37495ad27ba4eb40eb8b570291072623287b72d763cc49ec41c7844e1ba20e1c0c1017e2e820dfc7490c2e195c01a86d881fb06a41a68cfb0c7218f432588490d6606e48ea88d908ca023407e41a98d761ba209dc4a10275069e8be872e83472e0c02c4125864e185c39680350249066e5cc82df183503d607a84ae8333146c44f4185868a41520bcc5351005057eb3d821880bb13d402e41258e5a1c92087c3310249042e39f8576820b029c10b4097850e189a03ac32717d10176276836080b301740858059012e04144b3852b02be01d44da801313420c6422b8551103e45f438089b30cca5aea082c05d012e26a203ac0750a3a042c02e8105114e26bc085832100ea14740828731238e101433a8343021e025c02e8013030a05e40f886350e4617549ec81a70332112432841998a56057c2a8881d22f224049d38aa6830b042c19080750a3a041439891c7080a19d404b854508ca07c431a8650820b043c08580752c1a017404b810502bf142c4d4410f80b201744b3410596b61e3c5b4409780ba26cc02e8097136a071c4d5810b00ba004c4d0831900b2259c3c788fb014226dc40f83350e6e45f44d1810f0e01025eb58810a80bb041402e815f012e14ac38a8a24812f01d404b845f02be0c6c286825f10da1fbc082827c82bf04140c28a4d021601d4082809700260c843a3851d0e1e50c433a86870c0605940cc86350fb217549ec885502be27820ccc10500ba293c5cb822a830b041408596b11499041608580752c1a025c02e852b2d761edc33286810ce21a6c08284cd113215cc0cc85a5108e154440e881f22f245f4a67861a820b1d3429581050a1a1c54a67886522f221c44178dd9139e2a0c5144105820a2942087c6650d7a1b9204bc10f142e043c0858075012e01742958715141a1434009874d030a1ba497086eb2b5a568433285d5299e06e4432822922f220bc4df418584da2632087c0970a1a0174295810b030a043c0df881d22f211643b688c11396073c5278a3111ba55740de89f4821f043c0c2c0970a1a0174295810b0e9a1bac33294cf10da1fbc0df410f84da266204bc10f012e293408580750026151419087472d62147438794312b5a0ea40e14097821e025c009818504da261a0c2c10b06421d1cb588013034e057e0588999242e218a087c013021601d402e85452c1a1d3437580970dd256b434d85d50b4617b40828a510c62057a082cfd9018228ca04bc26d1335017602e80590026025c082808d041e37a41f5845f12fe25d42078972820b01640d4409780ea0174085801306421d1c28e870f286219d40f8809727b202342eb80fd8392083a04bc10b00ea0164b58964b01621d1c121851d0642004ca108ec9030a259202ec05912fa042c02e807500b258344bf809712e1017608580590e7603f44b8831712fa042c03a80592c1a22644bf800d08b2017207ec0590485025e085807500b2583453a874d0dd6025c332886d0209025e02c8a750fde068c0df407580ea26b403a80fd021e26cc284810b012e133c00688990529025e0cd852b0a12153c40f917d012d066e00989a0821f01d44d9807501fa042cb5883212dda14244d48b79133d03f603a805912cd01d603a80fd147101d607e810b00b2043c4bb9655147607b451e8a2b08a6066c3b6807483db0c6c3a686eb0f6e199434d81ec821f03f408580590df60c84b5896ed12ee39ec50f8b790bf903f608780fd048e388c43687ef04fb) (ReplayFast.packedGroup 6 0x536c30b965b0bee08a4292803115a6154440f917d00f21cbc0bb40798096016c0098031005a282a02cc323068e4efc09383692df254ba02bc04b0026016c016875c8097016c02c804b00ae0c7cb7689e080af012c4e98057128e09c403c803100962794114805900b60914b3b96430c4a1a9c09840578096016402d882b13c1012e025822909a60164050809700b602d406180f30192041c02c801700ae27ec40b8a0e820f016400b8057143103ce061822909a6133c02c801704062844079851f140103ce66884531299030e11484d3099e016400b8031143628f402bc37b00ae117c0438f3925c60f8a05ac04b00b2028404b805b0186032411484d3016a0c64b2d805900b61bc41148525042a00c4423855119a2207440f89fd13fe21c43f8917d07de03c438083450cca1b9c34d88452d8a1894175825d0f8202dc09d40c9863e5bb2061c22909a602d402d8a271252207443880f31b9225fc4fb81691412005430540b5acb608a4292805b0062286c5288ad30632154440f882722fa1dac38086652d76282c3d080c327e627e2050c0a1012e012c1148031149a293c13e881d01e605a44be40a18096281c018805b045209ec527821127e602a204bc0c90142041c04b40a18452016c02c882b064e012c04b805b140e0bb428e80a1172e289422b80b52ced025e02d803100b220ac527404b812e012c114852500b6016410a810b023e0d04089850d0a9e207443888bb1b9205a44b6411382d2044a08fc10b0452149401882b9023e14342a7881d103e21c48be8dc901e21c044fa952106c5047e50480d513ed042e1148525006227e4528850d0a9e207441391790ed64e9c3d091be8097012c04b805b00b205a411485250216044c286854f103a56a4402897c822725fc19e813e821701640188805149d012e02d8059042a042c294809705720d1408f804b0666044c286824b06c64fec40e82710d361894ad48943030a04ac12e8965018e222a089c11305b2266c9b3801512fd044eab6862504e2578c4cd404b8096025c085811f00b6016410a852905720d1450481390a9e207440f917d0e02199408995a912de00544ff898b08a604a414781fd1f92051c73c4129a192191473c825d028e01ac9da8498823f016c50383330b360d8c9fd82710d3618944a18998821700c4505805b068a016452780c3037a578c6d195fd0c662212061c03104e2267204bc04b0366030c04b810780b208a402d882b04390286193851d0141025e02c83270096147402d8097014341b42ff86750482028204bc0590186012c28e8097086a0ccc193805b172e02d49fd40c3809600c41148107103a209c061917910e21dac4fc87a1274e03c40b48980820f00c40cb84e08187030c02c805b006209c44ce861d2bc622bc12040c380b200c43838a0a8097012cb2a80c30a52153c40f917d103a21c4083811f1b9208a2083c0c30096595402d80590452041c189833302524fec16c86252bc60622083d6550a52153c40e805b020e2804ad4816912ed041e02d80310eca2824ad481690525030e0258031147a042c528404b809605ec0618229020e05fc02d4107832a041c40e419589f25ac4500410780b6016410a849f006221c40788341117605a413040c3845205ec02580c300b2041c3fa894a820f016c10a833327f61894af195e6818705ec02d804b093e041c02c83fb048a280432d80c312dd05ee0258059064e00c44128a4e820f0c840188059042a1d0c836862128b6565c47b937b0a8e1a52025c05b020e39ec025800d0a4a153c40e881f10e245f40bd8dc900b20654189833302524fec16c86250312578c08f4189932606244cd4195809639ec083800d0a4a153c40f817b103a21c46e4917d0336065408f419b820e0034500818914110656083800d02f645f402d95a902d2138a0bdc03114a206240d8404b9cf6016c0258229012e0ccc1b193fb0d3618940bd817f80b220ac108417b80b606140e5834500b21fb41938215032a232c43f823f0f7208ea04bc05900b621644158a06809739ec02d8059045214942a788270ed6032404b87a102fe113c3c0804b04e24a1c214817a82ff00c44fc417b80622672064c05910b2016a05ac6250143185c17382152bc6565a02dc22900b605a406480a102f605fc05a89cb1386205c4e6417f816a068a0bdc0b51379028602c80c9016a23ac4de89c50142185c19980b5099e272c9fd873f0ebd03260bf80b5819202d413485c113fd02d613480b4819305a402d40b580b605a404bc0311415016e02d896900b6025c2e08974812f016c018898080b702d404b852b00b210fc0bd89b902fe0cf44e6850d06321e3c064805b22fa24a441e85510892270412f8b9282f7016421f80b5012e14ac0a6882f090a02fc3c89179103a20f40df86f12a4a3f640cd850d04d258bc251875b07da073430c817b04f627a440289fa839b121405f8fd904d21a6c0e687b713f907362428a2483370164513861903ae066a0dfc82f22f22074018893482ef00c452840c98a56032202dc3190de214ac0a6881d103e21c4079817722fa1c6c38c805b0e021a8c34e85e90cd2204205ac097016a068e0d189ca83671c1c02c40b580b2025c3838b83105e1e5c43d826900621dc204bc097016a0284114417f8062273a05ac0972caa58bc0bf96552c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x37407382811ed50aee00285d701f64ba41ed964103b201f415d820507620a0215dc0050bae03ec97483db2c820ec40ec807d01be3974140c5e7107247e49ed81ca84ff037c727427d84de2c9a139c46d26ca1412078c0f107d60312119c3950189086630882190371089e971864c8433041cb0341fb811a057a0fcc233037107260b581690431071e72280e701c23b5a0cbc2e50479057e1f482730189056e0fd80c4821f0db406240eb813a24ca064c4eb2d91029629c888e80eb1bec052801702de03ac39f816b27de1d0403a95bb25c21bac374867b02b611841c481970192481c0a281fb021e046c2b686030c95043e24f887703f2510408740c98e7e1bec05280170dd21bac33d819701d656ec0ad8461071215649f792e102de05ac3a08075038e046c97788770192052432588ed02be464c12d40c9828e2d5c0fd820b0191071e07586fb014a005c28c873f0e8201d42b686bf0c06471c17a85f509f613147ca86aa832f0d7c168415f839e2c920adc73f00ea1942064c9e9019204e416a82d71775043e1059593019103ae37d80a5002e01d43d640c993d22b8c57f8acb05762972052c0a50c06183c39f81c6814b1cfc325807580ea1cfc32986fb014a005cae7860f0c06089c30b873f0dc6056c06440a5814a1cfc07587090dd503ae39f85190f761ba2052c0750e7e194a03ac6430df601d400b846127de118c0b680a50e7e56e4481867b071237b40ad8d63021e4ba495488b3001e5104075410f83f63cccad68b2480eb240c0ad873f0c4a573c21d807527de05b4374869b0d86046c0b58a690a62043c0af80d9057901d6ae7890302b60724481867b08ca190c11a95cf02b61cfc6b181c70dd217cc064873f0de601d4193808d264a08320adc67b065d03160cb816f13f6031450c93ef0595031606289fb02de065a062c15b018a286a0adc27d02b625c213ec269137e09c44c6827d04de27a49b389a684fb065c13e85390df646246d48a170e961bac44386651632283213eca13018a286c165815b12e209a4a9289bf13d24d9c138898c82b705ac0cb40c5832e03140b58970818b283c44489bf067214d4062815b0f2a1da44408a0d088a189439e826913f505e61f7817884b30e348b5838a847f460c2d7882d09120fcc1c641d783ae1d340c241d783ae066c1a195f083af0c7c0b481b1030a5bb409d86e90d365ba409f41278d360962092c74506dd02d603b92e2812f278451c866b149900d609786c905024b9c093401783ae00d40188059064e005c3a3807505fa0d6200bc1d7006a016405a882b04fa005a03cc18f0626068a02cc1a704da05fa01ac1d7006a049404b80790cb6016413796b1012e005a03cd6b1012e01e40d14097812e5ac40e4c7f5019104960eb81250069025e30a873f2b7e1e6c485403583ae0b2401881710e8e0c8413f876f06b20bf404b87070c2e08fc3a48861039200d496691df0c7e4f64a7341c98d8213a427586170ede09fc3a381c90ca629ec2324097839e025c1328058856f0adc78e42c983ae05a40d182c903090b2e13781a6859309bc13481a7105604ea141cb6104ad09f6138817e84f720847ca427384e609f413d82831d110ae615c8b1e858f16043e742bdaaa632ba15ccb0f0cd62b42052c0a514190ad614b850e8547171440a429f814a27f214bc43300a245fa052c0a5034d0876240821c852b011c9814293a45e0e2c023814885132a145398b8c850709f41de8e9684fb09cc13d83d307763a2a13dc3d707aa2a4a139c8d52ca60f641e1911484c3249c863425f894e12a4816425da11207840a7400b8612002a12cc333278d095625d895b0a09092eb288412834f092c4b3816b034d092e4d981a70e9626ac0d389b304962694198941f04d21e5c4cf887b111226dcad28dd8849705bc0d34103820628a2123c30700060a82025c04b0d6e151a10cc0310431090e2d586528457135c5678276845304bc24e82551272569a10ec3cd23721f42009c01317d508660098bd68423004c919420380262cb20ebc0131491073600984d88397004c26e41bf8026137a0d9c01313e506c6009897a8353004c56041a7802626c20d1c0131409066e0098a4a832f004c50a41958026288a0c7c01313bd06260098a36830b004c523417f8026265a0bdc01308b504fe0098a2e8277004c4e44139827204ec09f81e1200212a4860417783ee07ac81e414fa15241e40ee90da827f420c2548ff08277433c0f09084827341147ef9040826301aca51412b8ac60faa094c455089a283a093c6930cc5047e309960082270254ae5410b8e72473a083c6f70df2059207ec983014a263a079cb0b29f24642078c8cf031e03c441b83cb21f103c61eb966c8193004c5a540c3921e037c0738e52816b004c57540a18e6606a204bc013176101e6009949080b71bacad692e1151501660098b6480af1ccc07e404babc606f4afe82408063004c37f402d84ca2d1200bcc0d002700b403c804b00ae016c00988bd042a0d2c0a78323293e3564120825d29b6185cb2d85f7002e01641148525108e590c2a886a7103e069c4fb402d8096015c02d8013117a08541a5814f0646527c6ac824104ba536c30b965b002e01641148525005a00c44aa8551103a21c407840798096015c02d8013117a08541a5814f0646527c6ac824104ba) (ReplayFast.packedGroup 6 0x69a00dc0150036238c00984610036005493f807702be0104a77401b8026012c00a801b0082023c430807100da11840b8811711121b840c282710312062c3a5856a83172ffc0608a848313222429c88ff026e36f20c2c96502ff03044c8417180e205a60b481711ed609447b24171838e0a047b041699ed23d8c1298f7082b305647ac8f63049e3dc20acc1591eaa0af47b2415984960a047ad40b59d323a741408e8c803702d406f80dd0026012c00a81170036003c4309695024e1b8423086190c1a32040ac83a70faa095c178823b01e245a420b831682b311840af401b822e1a6406e815f08c202c400d81591d023a241278e9682b3056412582811d05056673e82bd1d15045e0248271022d02d600980b501ce033c230886102b205a406281ed1eb505a67ac82c91ee10566425857d23e204ec7b882a31ec504ee14c81ed1ec9033e7b481ed1ed502d60098015016a396a00dc215083a006c43082f12ab502d605a8e59038e397205ac0a30892158c2308861016a395415e8168816b49ac72e864b05024aa472b405b9d4e3ab415e8eae80b3016476f824f1dd1016614082bd1db5015e76e8ef3057a3bc2025c16f0025005e8bf966f1105004e0c28171006205640eb874d002604ec0258058802705643a6803102e2075c009820304da073c0d4401382b205fc0eb805902b25bb417a834103ae005c18386ef0e9a053401880570dd61ba402d80130cca1a6c0d3818f0366066c13a85370312062c8be8e110e0a065405a80ce831714dc43a87910e3a07a465741898bee08940c482ef0c4a21d438e417f802a06c20b8c15903ae09940d3404b809606b437541699cba392c748846111c504fe09f816915da4fbc4514169827e09c413693ef1699056600a8170827f0ae41388b068267062c11d41278436085405540eb81d60a04125910a81d7455c1279100802b05ac00a40d58a2a11b49e480eb0a0900560b4801504d2068a00ac13b02d6005203ccae10d4e2c8200ac185063a09c40bf831d04de05a400a8d9f006201e40cd81a7031e06cc06a95d905a6046c09f81590a66049c09940d5831e03540d9405b80b6368c2b5431d82d2068a18dd225101d018621c85c500c209348f243198f1a072a18bc53924210c4e064811c862316f4187c1cb25fa0b5216fc47d02f509864778261217e12b486b426189520982017c2df005d0c36231812486170fd405542f38dd61ba417986508613445c12590f2860f0c6c0d34303a5221cd2179c657117d0b7e16f862d22c10bb60a981510fe50bae023825885d313ac57b913502390b9e023811507150b9617282e721ea092c8a042e784a2091c87f42e5a24e43ac07a911a822b145408a42e3a21203d48aa40fb8a7203ec9e442df8952129c81841db872e254c0e380f52122076c82942dd876217720e6c3b10399072e1d881ca85b30ec41bc42d787620dda0dfc3b1037d0b561d8839c85a30ec42f3417b876205ea062c3cf01890b261e880c4857b0f3406242bb88a2031215bc3c901890ac61ea80c485470f14062429987860312140c3c10189097e1df80c484a70ef4062425187760312127c3b70189092e1da80c4848f0ecc06241ed87b203120e4c3d70189071e1e980c4816b1d340f6409d816a0272005c30b001506f69f4824a83131d34325405d8a060172030c0610545058e17c824682c3041c48a415da68a03c207dc5150a7214f4236917f0ba612548f8800f047d03d61e380c4819f14440c440cd819a033c79382af1ea1033e15882b6819b3c6c7a1400d9232046ca18800c818f11b439492e7024603d205fc6b5159d02d612f901f095a455a017d137224e405c26484ab023600bc006409da02644842559130809302740248a54813b02fc0608abc813714b40624095a88a141203eca8f235e10bc26383f30c3d008625c84bf084500160018053198e4ba41ed85b30bae03ec03e8095029600141c88021018e470c0908029013a02d404d938b019902d602980050b660e442eb80fb25d20f6c04a80b502950336282816301a1031e66385d700fa02d404d81490202084c20d809d091e0aec063409b8282057404d8515018f075c0b8409b892e4f9c04d40b588da4cb2010c0050b66014c1c88003198e175c07d92e907b602540a5807d1bd251c4018815d0576008404dd1f709110086429932c800b000c2d98053198e175c07d92e907b602540a5807d000a37a401892910576008428291d507e60fd48fb81650052033c0b0815d162e093c14c40218006014c97483db0b66175c07d8095000a37a401892910576052c27d802116a24cb2010c0051bd2014c2eb80fb25d20f6c04a814b00fa00a4010816102ba031c8ea91c3096e4f3a010c053198e175c07d92e907b602540a5807d0052026c0028de900420a6412880d08043052c0a484b9265900160018053198e4ba41bd85b30bae03ec1ed8005012a071c0a58191019a008404d809d021a02d430c8a8e816b0f6c0a585d700fa02d40de84bf029106f621185050812145c18f94d502e103362eb80fb07b6052c03e8029016a0334067813304a606f445c856d039102d61ed932d029502560298cc70bae01f42d98003050202540149287294a02d499b875923a902d623a8477016a195215dc5d700fa2422140c0050bae03ec97483db2c820ec40ec807d0576)) (q (ReplayFast.packedGroup 6 0x1d9c04d84430c4a13941f7872106921a6c25a811104d22dca0a6c04b056627fa013c04b0142009c54889fe804f009c0508b88805b146442e4027809605344de804b002611840138bfb27de00b2013c04b002614ec39c844902f2009c31286cb0e4e0bc4504851902f9053606085350026042c025815501a214ec2308739029a030c22486ef137a27f492083ef0a2609940bc87910f2a1d6c0d386250fd61da4233872708860a140d18f750146092c20641a38a761ce417882fd16c215343038643106a1c820bec35f02f9066e0dc81c511d9065e3499126832b595c0c9418f84ba41220c0cca5045d05fe8fd82dc805b09f401641718a2e3b0a070c0e1061203d412890e681c344f487d8247224503660b880d901c20a048734171a1f64544127912282af08b45aa413b855e409a08bd27f23ee10c2082c8cd091e15f406e801923e103e66fb81c91c19039e2b180f081c3036488240dd8afe0e141fc403180621454097855f0a2e0a4c0788031025e0ba206cc2bd049644aa05ac15f0ac602d406c82990546456206cce8d226607b489440cf85e24d82061c463002502be244964880f7065c216401b80363da2039c07301be01de0ab8a790956129c807407381f201cc25584ad1ec501ce6988f1e80d7005403d80d10026222403d8013002a005c07380c300f602bc00980170dae14e40358015027501ae36b806b00e601dc3e5813c8187004c231801680f7004c00b8463002601ec59280d902e101ee00b807b0116021c17680e1015e004c0938889019e556c36b80cb05f614e406e825b0b9a18cc0618517017a0c2c0b040c3815e005c03d80870026222406786d701ba096c00a80c3022e262a05ec08b010e02f206ed06500fd030e009807b015e222400b80cf020a021c00a85cd2ab2570406e80c303c6427209dd27f01c102be00b801308c6038400a80af24fe01ac03b815e81f33d9c7bc84a91e4d02be00b801308c6038405780eb0146005406e80f881d7004c3a586e881cf0384471927f00d6060206ec0dd1576266206ec0130892036400b8b25019f1d2c03a88890f5a13cc37688c30c6615ac97081d30b465852061cf4b018609c40bf80c304e22592061c96f1e9603044ff407b815e052c051807b01be004c00a801701f21d2c46180df040a052c2c681d503e602bc0af80f10faa49ac06e82d124ce382a03dd64102be02bc72e87d501ba16fc07380c31cb2071c168883301a64e8c067807b107247e4078814b039606fc24f847b2912089a073c0c3015e07f472e40dd9ca2037c73740cf84fe3982057c0130102052c06e80e7019e02bc025818f1112005409d86770656096c79e862503ca262c0758a6114ca49a452f418f8102012c0a580dd01ce033c0b8874b0f5a09ac0af80f10bda173c1218165060633fa057c0af0102052c06e80e7019e0604440851719ea24943a7855b031e05c40789337082e0df40af8f6b0c9a07fc2e786330482058432c86610cc63db403c811a831f109c07841818e9624fc21388c2827702c410a8374815f0204057410581c2005c00a808724fe04140a28147027505c63aa827104ce2e3209dc0df002e04ec7a78f4d1e3a3c3c2418211037e3d1c40383dd24b23d242de85488277005c043804b133209c40f781fd17b23cd4160858d2ab21932082c01501c20204051804b01f303e41388bff17b2085c54240f995c22c2410b8a6281c3004c025801708c6038409d80f9020a2ab209dc26d04e2038400a80130096005c231888101f204145298b4f16762d3447f87ad0f3e046a082c619032e4ac207cc013002a2c94068861902960414958823d151e021c0a281470fe650140c080f881c3012c070818f04e2099c4de40e1802a004c44480e104e2045e4b280eb84e209bc4ce898f1322069c1b893ef0f22266c8be83150a261c044cc866509e5038600a804b12de004c02580171112279c50589ff13fa557429b80c10f2a1da422286250f5a281a06cc74b10d202762f682f280373d842548f20802f005c00d8013013a03640a5815f20d219443a580e101d6039c72481c71c9503ae7788e4703da3bca070c0e501c2178c4cc40d9802e006c00a80d900e2023c02380eb2326016c0728f57118e0af47b540d9802e006c00a80d9232605a206cc0df01b23bc407ecee705023bca075c0df01b2015a04ec0170036012c00987d502be545403794570ba2175404788890ca2011c3a5814500fe046c04e826100b207f4072807901d6447200bc0fd002a004c025801b002e05c407081950276045a0cac0c503da3b820b8c01702e2158c0c4ce9d057a3a120b8c563161904ee07082c91dbd045e77d80e11d2d03f600a91930026012c00d801708c2045c592819504f605c4a8a806f0baa03f4a198563028a016475e8eb921ba3bac77d8ee124ee3c1208bc013002a464c025801b002e04ec32181170352515c3fc818e822f464cb278b811126045a09dc015232608f4b278b810312045e08b8158802f005c8c981a2802f06140cd8461055a20c411e81bd0b5641f432192d10c0e0044007918f07f25a1c2ac8489056a005c08d91f30352045c09d8e4f0952395a0d4c95905e247620d1c91d276a01bc0ca823d033711848ca4195964a096c230817101fa05b20c7c98b04d226120c5c46100250626449821505050616556817184da) (q (ReplayFast.packedGroup 6 0x432412390b2848705ac87790e304a643e20b5c16b2226093c89d416b848e0adc890401382d6004a095c12b0025039e0738012809f013c00940af815e004a09fc13f002508fe22e801282230444009417182e2004a085c10b002508eeb658012846f0c4c0094233861a004a017c02f0025047608e8012822b0454009422f85ce004a116d26f002503ee07d8012845323fc0094227a392004a112d06b002508564418012819303240094205852e004a101c25900250496092801283ff0ad400940a5814a004a0f9c84f002507c6452801283df13cc00941ed8a7a004a0f4c887002507964408012836f06dc00941e38cce004a0ebc433002505b60b6801283ab45fc00941cf9b7a004a0e4d3ef002507169488012837f14e400941bd8a2a004a0dcc739002506ce3a780128363159400941ad8ac6004a0d4c5610025069e2af80128347156c00941958a2e004a0c7c0f5215d015e009856300ad06060098515159905de8fd94b4826304c493f415b87ce056a05ac0b500250356009853901a905bea0280f082d711d408e4133a42e3c0a095c0c307c612dc2b0874b0a721414001812a81cf04bc01680e70e8a05bc08581770e96127c016812f09920b346528aab0d2614e406184c708ea0d14246814907ba025c0be899908e60e84099864d03de07f413b942720f104ce0168539025e131c23a82cd0992127c1558ca51e5e0d14555848d0d2605241ee8097031205f44cc81fd20563f548aa805f00c703b418c404f825e00b40618745009e14bc0b7817700c61932095c56101861d141f1812b0b6a4cd40a381630d25018e097802d00c6039e045829501cd018e09782cd084a1b243688277037205bca13893d25e205aa027c12f059a1b4436484f12dca042c016814f0186018c02782792a6e535c180863f0be215840a3933502bd018e29c846d0a2a51ac31f404f825e0b34b728063021600b40b780c3132a013a031c6d1021614e425b863f0ac251aa027c12f005a053c3a88177030213c402785392d96047427584fb09fa11d40318149010e063c32087f9131604cc551418f805a030c0a787510a7204bc0bb8181059a1b4408e84eb09f65b2c27e806302920f8c01a864d037206520c0c539194a0604b6584c909d613ec27e951b00c60522027c177005a04bc0c7804f0551063ea02802d018651549f08697035505ae0b5802d02560344219814f093e051c09f81a103133dec7ae8f77043a3c5a0bed0b921b6435410e8fac82ef00b4046820d005a053c3a880c3011a039c0af8005800a083a0a7c74b002503760c78177029d03168a490f5057a4502018c23705c22d52016c013005a158c018402d818a004c018802d025e14f4b6584330da24ba48f896e5003202bc2088033062d02be219917f052e14e401980ae818b00b42358af9025e004c29c80dd0346051c18284c90da236f40624167a2c644e41409166818b0bac062809722c644e4125911081bb04bc06e80b525d2059c8f840dd806200b409793cb2c4a015c05a8ea125d224f2062c1f125f1015e02b80c5114a0b248ac40c583da0314886405783123a62018c12f00ae004c29c81b7014a0c4c2b286d1226a145c01891f1001e589412c80f080af015c06e815e81c30ae43a2801281bb04bc02b802d15f20374044808500260ba4b65811d0346051c0b784fb08ea0384014415785762f4a07cc48323e903863a280e1012e446c8a082812291038607080f9048e094c87c9155219e3f2401b940b160e0a3c21780a7057609bc59b40f9a17e3ee4893828f13c103860e38251012e44ba06ec013025e015c0168af902d65b2c08e81a302de0374037808f052a038206ec4f101ba038609f82e481bb464c01b8047280a05a4047940b151e5a543fc8049068a1e9202bc12f060a04bc97482cd0da212f425b928300ae47c2057d22f071a0374247405780ba03c4019814b266e2182016c12f005a00cc00985390ac6015c29e93c90da244d48f8800f01e208fc02ec05d015e37ec0f68c80815f0ac40e38c8880bb03e46424057805a004c3a2802d0026158c29c816b00662be409786932c7a09e421b805d028e3e540be811d09920bdc191829b09f611cc8e58425015e15fc070895f0162069c8c9816900ae0b8402c80db02ae075202cc0591df5015e058921700b2015c1288eea834f3734950405d805a004c2b1812f02924d1c078402d80262be40978539034e017428a81b725ce4f2436486d125d247c400c8149021213c401686910afe5b94019933508c20fe202ec1a70a722be40978149268e056c07892e90abe0b3436891f10032589414e952f05fe0c0499a805d239615fc6de83f8834f14e46de81a9025e0c14b65829327de02c408881a6835304bc29c8305098a13fc27e84fb09921b24b6582e90aca051c57c80af0d2609e4a6b8461064602c490b81a780b23c1a0d1c147281e0a9c1788b812a6d05f613c817d025e4f2c9cd856304522e0416681252c5105f629c812f02124f2418293ca805b1d140164179a5d204f20aac0591dd5053602580c1059627fa088d3ef00ea485a013c0270137222400940278096030c2248027023614c40a680c10466026c08883ef08861fdc3cc92411379044604d804b002611844fe409b8096009c08d80c3029a08cc0608531002614ec2308739089253fc3ca87930ed2) (ReplayFast.packedGroup 6 0x3b4038807f055602547ad805f063102561ef8f2f0c9902060408fb6807f001c01f8089893e02060e5880d107607f41684045815602c404c8224807f127c0a2803501160f7c0108075028e3f0c7e98401008a3e64abd803f0fba1d8c0774045828e127c0a2803501160f7c01080751f863f4c0228fd508023e3417680710b620202022c045102502067e9859f0742127c3b08f9f055e01940e58809100e47149ab931d05ad01d6240821d007a073440491c50efa0b642c985a70b3e40a40509076800f00d40a28147093e01d404583e3035a020404480950902087401e81cd101247143be82d90b26169c003901320b202860509380800f00f424081cd1012471416c85a70b26159c40392590efa087416a800700ce4dfc7f480a1850e06aa04acfd7093e072c406883b1f7e07f46a6408980ea0f8c0d6910d00ea0f8c0d6849f0396201c92c90ed028a127c2de82d500ce4032040c07507c606b40a3849f21ba3ebc10e90ba80eb01d40d6805d8102071c02e40818102094407a90e4810302548784075828a047427581bf0362031407b82bd2265016e0088019011d016606280f71f7e44cc1089128806b0164046802d010a02240a281bf03d207940c580c7006a4da42be91f1027900d60108059011a05140df895f006a131202cc08d010a02240a28147002a080c05781ad00b61ba40408029226a01d437586e90d7e074c10f869b037e031405080b3045602c402c824b02a90286a8880a1014602b43d980ff2b86040a059c1d10d8a05b203ac6e9226a01d404886bf0dd606fc05f80a1089204dc0ec849f080e58542bf85b101b202cc32586251086056408080c4821f25dc0608bd08203040408783fd12ee28f41f28a2a820325cc0608a1c8103051404040b3818a040412582bd2182404c7dd909520b203b403280b282030404867901f1f92448464d909e8203093c894405b80b602bc0d68147011a0224101802d028a005409681c9016206fc088816d0202192ca1b88ed038205e2096c05b015e06b40a3808d0112080c09b8693012e04b489a916f22c644448b382011fb504b63498166824713ec01a408188ea00d4009405b815e051c02d808081ef093c1259158810306b404040c5a1da07c4140910c81031b1490b816d0c95016e0428089028e02bc0468203005a051400a804b018a03dc90b80b1089202040138123029a016a091c0b711622fb410b8c42820303440d0805a81e709bc14f40c58c2608c40c8832301e65394150889d067502be0a3808d0112080c09b80af018a289206ad0b3056e433a063c04b0055031604681bf029e06c40a286da815f023404280a507f600dc09480af25520172057c08d07f600dc09480a5010a44ec878824b25524452052c0210c990256125911480bb090c14082bd21c101168db81ca805700ac09b814701e100ae0158145012900ae02285af092211b401581bd037e0524096812309820174001921300a6031c0a981150a0a0e841fb81650cf200140d5405d808a083c2488149025e01aa022c46d005600840eb81d5028e011411f802d000a01aa022c1d5028e11b4015804504260e8c02e80ae808b07540a0846d005606fc97385d30202051c10281d7037a00640a991f10702041c06a93350132052a021c19502a6466201ac1bf226a335a015c11d028a057a010c0450042051c0e28137024a127c0c780c5011a0f8c052802b0c2618442d485ad01620a9c04b817d026607f44cc402b8c8206a4046808b0bee010c0a38137020e00ac9f0803502ca17bc99a80e72a2a01263fc8998806b051c09b8693010e023400a81bf093e11cc01a85052a2a47dc3fc809704b601240c4402b837202340458147026e06fc015847319ae1b240e1402b826e0674347802a8387109436a82a70cbe3194b1440a58042063c062808d008a012c2f680a502ca099c03540a58042063c062808d0096184c052809b164902963098125009600840a381c5026e063c0a280a5038616b41538329037e06c427780c5011a01142fb8043093e032c36781350fe6086c99287f90572261c0be96e120fd070e2d491ca831f053c37585a9013904de236822c818b00840a281bf018a1b6c0d840c5808a00840a281bf005a06e47ca813c808b07140108145024a005402581bf28aa00b402292e728a60294264814f0372175cb1e8137018a025ca7287db044e559438980cd851206840668b4104c62df2062c0c505c6071c15b90fe826f593c0ed8998808b0714a2a802d004205140a38125002a012c0df86bf0ba61b2c2ea811d047608dc0c784fb2c7a0b9404b82a7008a07b4a778a81026e070c0ac41ed802a53943ed82272aca1c4c0d08158838b00840a2804b0bee06fc02385ab038a010c04a83912816132c20a808d09920864368806a812b08ec54481ec804306fc07881f902be017401081bd08da00cc211809525a10086b28940b052a00cc01041f981e216ac00a85f7037e057cabc83a3020e09740d4804303f202541c8846d0a0a47dc20c814a800b00141064095837e004414a84b901290976078804b037e06dc0d881cf04ba4eac0a4812f041e01aa133c12f0d920292132d18f02950976028920c848f06fc244418f848e0974128818e84bb42c412590bc84b3096412e913f0502446212ec1c704a6449212cd153225a09448a34247a17e)))) (q (q (ReplayFast.packedGroup 6 0x1e01a8003003205140a38007002e42fa00cc04700e20f740474017808e06fc24f8017011e03a4038918320223ee48909205224d005e1ee85232022067c7dc40078006011c01a8145028e127c03485cb000e3ffc80f81eb002e0f8416a80210fca408441d85952969005e80f8393047645a48c1825304920a9c80c8ad1035a1baa003c003028a0e4c11d85cb00d206bc0238035028e005424f8007055e005c16a839f005a53bc8b48019193600fc0ee906e8033007c78980c114b1005e15781af0fc61f9c95c922502321e0c076801e800f000c2e58069093e433c00383e105aa00843f290d1107616540f394b4800f433c12990c9035a4362001c03500320aac00b801d0032000c0d6805f000e05140a3849f07be004c3f980910046404415790be804705d403485cb05aa1f8409d8fa91ffe00f40768756803b000c0d6801d000e429200cc003035a007400390a5000606b40038145204e05d400181ad00be001c0a38035002a127c0328023005a3f44076801902321e2c3d78039232629fc05c80308073464c05d80319e9a4b3c7b8402380ca05d4001805f000e05140a3849f07be004c3f9809100323ea47dc8fc90b960b5497b92ce803300f445a4003803a017c0038145028e005424f8021000600c400c913d21323f0480c86290046167c032956505c2018200cc0310116000c010801d00be001c0a281470096127c02d804500323f34811915b00ca167c20080608033012c00a8147028a001c02f801d0042000c018808b00b601142e280191f163ffc8108049007a167c200843905ae3c8c3e980d101a6407c12281eb036900660258147000e017c00e8021000600c4045805b008a006403285c502ea0fec17084010226572c7e58f73012200f4076824d0eae1ea40dd4019893e012c00a8147000e017c00e8021000600c4045805b008a01942e2808700ea00e40ca8117003101d62e2824d087206ec3fd817a8073019401c81131e263dcc2cf8060807300e42cf859922a100e603280611d6e3c4c01c80d105ae09148cd4061807a03b49ad82d6808b3e7485090a3007a167c20082d70fae21049a68223008a10b40798ece80b700d402582ab00d501267c59021007a167c20082df05ad00c60018021003a017c0038147006a051400a849f005a464c01182b71ee2454c84f803102d644d4b2780d522a2246c0304031849a10e412d8b748047426489f8fc1203218a47b480650b8a03b412692bb0231000e0108003029e194a001c0030042007402f8007028e00548bd80190042001c0a281bf016e008c02095cb008a0654112895f1016140ca2980890989008e05b80df118d006679f8f4d1e263da47b98f71007a10042df81eb0045000e0a2803500b65154010801d028e0054025865303520f8c0248153024a04dc00180990031000e0019335059a01aa00cc019002206fc27691f728a617c404f81b10e3e18fc12b80cf05f62d84b1481a4803b001c0a38137006a0514025806f0aba00b409a82ed0fe6007479792490ba201d401082330c66194c073814f0d920594095850101320fd4463803108fe01fc04b93f1030901fe77f80db1eed00c611e803080eb00d40a2855d018600b200ec147028a00d42ae8135005a1fcc04882ed0556017c003849f003a3f348699023014a0f7c26491250baa019c03a401d828a00d42ae801d005a0f7c052401d828a00d42ae8147026a00b43f982ed055601bc02f8007026e012c24f84c9023a307ca8d85d505860afc27e801d00fe42fc7d480670b8602560768081a5a60b5200ec21b030a4fc400e813f0d26409203fc21b012201bc03f8067030a4fc400e813f032d01fe155807507c606b47e84075807a03b408c878525721df43ab87e3089615d40b982d520ae11fc893405f800e00d40a28147093e42cc8048fb501da01fc040855d005a017c871807500ce43f408c85c325721f8c16a4075810200d4797807480bf051401a80810aba00b402f83df1e5e0292040c145006a001c859807f028e3ed480480ed093e423c03281190f161ebc110407fa0120aac157855d211d017e0038dc7028e3ed40a290092166371401a849f00be069c1ef802d2c9e048c3ea9051266a423c0ee936f2201017e03a8145000e40247ac805f216600d40a3802121de01fc06d8ede80ff43f487d80711f6a402424f8041008a023c87c85950b7201fc88084b70b12020467c908e810332943ea82c3026a0b6a03fc0a311c901d60a2800720123d6402f8dc7028e3ed48598dc5006a127c03f804100ea008487d8045010201c404790f90b2a0254044910111ca16ec051c78b014320ec16e40958352440a044c145008201c40a384b70b1200d404785cf037e06c499a946b0e3e02649ba863f031a02f417d8256810300840208035028a04744af8861030501fe0038edf01b643bc03ac00703e100fe0f58c9a800f00d4003802d002d001e0038035028a051c00a849f01160f7c010803f00fe01d47d3808101be3c3a040cfa70262039475a407f807e001c1ef8015216201fc7a3813101ca3b5203fc03f000e42d41ef8021216e16540a38fa3028a3fec0768035093e017c0e58319101a0aac41d87d505ba16fc840403f828a051c24f803f0102022480580ed00fe42441578065063101fe24f8147028a001c1ef8021007e020401a80892016) (q (ReplayFast.packedGroup 6 0x6f400390ad0c9501260038043071215f41c5800f23e2001c02180370169010e003800100ae000407840298452001c01680290002012c035814f0dd20ebc0ad9195041d00a6000814f000e00b40a4804b00d6083437592e9268e056a003c001018606fc0af80f1000e052409784b9098200a4024804300a6083c478959301d62662024c0c302be12e40788125037e16bc2d9838103de0a9c107809711e2077c4cc40438186012c01583908053030c000815f097255e407881bf06fe0df449b81070085001e061800102be0e8cabc80f1002a0084025814100a2013c015800709f6032423a8473096e06e4073802900920df454780a7000649fc8e180cc8093030c07893ab041e0122027c22918c207ba003c001018603c4028814102be0e8cabc8021037e001c0ca837d020e010c01487bf02a24cdc03e800502de012633b95931331001e0a081bf098e000406180f1009600ac028815f074655e49d583910afe038c024810b000e013c31f88430e22266406180210ca606a4000815f2a564cd49ba814a809f030c052400782160084003804f111901260618021019606e4329403d829e011c01e91830dd500f601e8385029e0272022c46f0cae085201ec047006e0e3434081ee80774b0432840318d5206fc01882030022003c8f881430afa0e2424481fe807316bc352838d0022003c3548143048d00d62e992ef006247c4007820280630414917401d803a3bc2012c14f004a451474c825f2251009601282b10532447a012ce8d04a23a52011c1bd032a4fa200fd2e91f2a082200ecee904a63bea00bc389006e0e2c2be858502bd004e02e82428013012c08d4007868a219ca9b810c8007059412080248003051c0a280350006006411d84c9023a004c27e84ff08e6001c00b800100120f843f98021003a007c82b90930a463ee42ae951b058600ec1558c1f04360e6cafd9126803f00d40018145003208ec00483e100261fcc010801d0002005c003811d08e613fc27e84c9028e127c00f855d2a360b0c1558c1f043657ec15380231f2603e482e402380463eec897828b0079008e20581f700723ef200fd0951f3640d491a9203039500766ff93ab014e05c2004c001002e001c0018145006a006411d8047028e00b48b491830aba40d484b8ff3212642547cd81f70ad1000600b80070006051401a80190476011c0a38015093e000400e800929de45a48c182a7003e0a047a0903b21520a2c241810e803f3fd484f8f3f207203b40b9803b051648d40fb87a30106295a004c49f028e051400180350032001c00b8001003a002426483e1004208dc00f90a11fea427c2ca80670b7a0b543f280a0803f007c84d8ff70046159c2b885c3214e4a6c85481cb051e120cb6d40238046152200fc5bd0396201c406925910760b540338ff90b2a0b7200ecf9d1f0a3e7c0338311050100260008017000e051401a80030032047423984eb0476004c2648147093e0aac016849d09e21b441f087f3004208dc048801d273657fc01880091f3e3e447d081f701c100762d98dff2756029c03e400989e20aac9cd95ff001216f4205801f1fb9000600b8145006a000c00c811d08e613fc27e84c90476004c0238147093e1e24037855d2a360b0c04780290556307c10d80912bf60a9c01880450b7a072c403925905aa0004033804908163fb42cb801c80933e0c1cd8f8e808b127c0048fd51f3200fe14689e0801300247f4806700c500261458009205600f62418bd4806300c480f8fc920de002603380ed001100c60188f971f9e07dc01cc28d15a100c62de801f1fce409401d839a803f019c04a4017800e000c0a280350032051c24f8017003e42147d48fff217e433c2ae80ed00ce16f41558080803f051401a80030032004c00b87f30122001c08e84ff0992051c24f801f2182421c7d590010f1215740768067208e0aac004d34b02e600ec004401f828a00d400180190026005c3f98007023a11cc27f84fd099208ec0a3801f21063e943c4855d2a360b0c8208c1f043657ec15390c509060a445ea401f828a00d40018019002e0f8401080130fe6001c08e84ff09f613ac264823b028e127c2de801f0aba0aac01889070326164c01c90cd20063eb42a48067206500e62de831100ce00747c34031aa3617540df837d02c218cc0e8401f893e3fc40338310802f001c0018145006a0064016855d210a420c1409086800f001c00b801f0062094414081f321b900c600b8007093e172c034830e803f005c2e58069000e127c187801e80471f8c8fc81ca803f005c0038003028a00d400c823b008e051c00a849f005a0a04a77916923060a9c00f8f8d1fd240ac14581dd2db9007e15381af055e007c0ee80dd03ea3e6200fc2af1936296456d80c11e29005e0038003028a00d400c823b008e051c00a849f002e007c01694ef22d2460c153802300623eec82c912f03ba15a2018c2af03d6399452c8adb01823c42011cf8920263f8c80b81eb2dbd007e00b80070006051401a8019028e127c1f08021003e404c80a85bf03d616540bb81ca803f127c03282af003e018c7dd401fa59e0c6c0e54017800e051401a80030032132411d8047028e127c7d28ffd218216fc00b83e1004208dc8618595003a43142d786df0466472a00ec48302fe073200bd1692306410486281e10ad1) (ReplayFast.packedGroup 5 0x2c0af8047001a001c001838d023e485a007c0e500ed0036001801d01fa09440e38eea800f0004003815d0026001e00380010236003c0089195057600340af8047006e0e3404782c50b5e01b4037896101ba04e41468129179d004600780070002046c00181e5002a004402394ef011e01b40b48017028e01cc1639369008a1b4c2e682590872264200bc04729de05a4047806f0ff21f0c30c807b034100460af800f800e00041d680190022564c8b494050212003a008c2bb1611003e74f8148801b04a458140078002046c005800d0d52000497781e50006006400083ad23e60e9c74f87b1001e15f40a493690212122c0c0800701ad0036000811b001600340f2801502be011c0a2814729de023c03b801b00de0b1c9b480450da6173412d81a0801b00040af8047028a051c1c68077045e0b1c0dc80c8801700040ae8012800f082cac982cd00f1000e00880410002001c0098023002a007cab2926b001a002c0a28147000602c41c69195045e16042d7809312c203242c586ad00ee005c0174003800e00440098023002a007cab28169008249ac0058417070a000cb4a81a1024e194c32688312a7e068c12082ff08de4cda001c013070a2444047814702d2005401081a10006194c0d19250804305a410a846f0342000e3898002803f00040038013004649ac00680110082002c8c1936927d245a42c0857d03ca1b4c0a2814700ee00bc27382a7002f098414681568023001c0af400b800e009401e8012800f00043f48001000e21848f940078c320004960864c800306fc003802d0086002c0c581cf036600040159169002201349b480b50afa007c03540118022010c003800b031606fc0e781b3005645a4010823c8023001c0058195031600540108029008606fc00081cf036600ac00881e51d862a3c132802d037e4da449b80cb098d0046026969526d24cbc05a400b800e010c0058011035a005a008c007006606e40218029005a06fc0de8235006208ec0f180cb122e0952005c0290092002c90b804e801706f42368043000e4654014802d037e002c008821503fe05042be84c525ce01548f8803510c20bdc11c4011837e11b40de800b036e46549a385af022a212c008823905ee0be43bb803904e6095407d404f8092012c0db8015016205b4027805100a6026c0138a6880a7010c003934708da00a401681bf00b6058c029405b88da001c0219347022a003c00881bf2086050c0b18cd3091101460218007268e11b4014802d037e155402880532086334c01c4053a68e045400881bd2b82161c2e983f90912363465b8281198501460218029030e4a8c414404f88da))) (q (ReplayFast.packedGroup 3 0x9c0258b111509002e000814f00161ba497780b48017053c001818b0dd6002c02394028017000c0009345029e001e0a3805880070004001814f000e00f400982cf0dd1001e001814f000200ec0af40038096001c005800300024d140024003801a057c00181450002003c08d40038016057c023801103ca000416393690022001c0af80850006079400086d70242066430c8605001610540238385032a24440198017170256dc0848279008a05942e6865100320a940a284f08033068c24440178022001c0f28001002e25849bd85d5040d005e008800702be021400181e500021b5c09081990c32066c0a380448023) (q (ReplayFast.packedGroup 2 0x22a43744007800600140a780c303de16bc04e4005800a012c50340058006030c054808d01e2001400180c303f5000e00080030316001c9a286a900ad001e0008009016a000c00581ad000d002e00680b500160004001818b008e46541c685af058e05140a384e7005e0a9c01f8260801b005400580030136) (ReplayFast.packedGroup 0 0x3000a053c0618001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36889 : (runProg 6 (evenMask 217) (s36889,get4 s36889 0) p36889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h60 h64 h76 h78 h80 h92 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s36889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R (R Z7347 u92 92) u116 116),(R u1 Z3 1)⟩,⟨Z1009,(R (R Z5141 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1936,(R Z5730 u103 103),Z1936,Z1936⟩,⟨(R Z2757 u56 56),Z6612,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z141,(R (R Z4124 u14 14) u78 78),(R Z7578 u92 92),Z141⟩,⟨(R u93 Z1293 93),(R Z5255 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨Z2986,(R Z6841 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z489 76),Z4292,(R Z7752 u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),Z5383,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R (R Z7021 u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5072 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3418,(R Z7172 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7378 u108 108),(R u65 Z28 65)⟩,⟨Z1091,(R (R Z5159 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1966,Z5773,Z1966,Z1966⟩,⟨Z2780,(R Z6656 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z244,(R (R Z4147 u14 14) u78 78),(R Z7613 u108 108),Z244⟩,⟨(R Z1354 u92 92),Z5312,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2191,Z6034,Z2191,Z2191⟩,⟨Z3015,Z6885,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z541 76),(R Z4392 u103 103),(R (R Z7776 u108 108) u116 116),(R u76 Z541 76)⟩,⟨(R u93 Z1530 93),(R Z5416 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2381 u78 78),Z6214,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3258,Z7060,Z3258,Z3258⟩⟩,⟨⟨Z928,(R (R Z5089 u14 14) u78 78),Z928,Z928⟩,⟨Z1799,(R (R Z5563 u60 60) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z6496 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3493,Z7224,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R Z7513 u92 92),(R u65 Z62 65)⟩,⟨Z1146,(R (R (R Z5180 u14 14) u60 60) u78 78),Z1146,Z1146⟩,⟨Z1998,(R Z5827 u103 103),Z1998,Z1998⟩,⟨(R u120 Z2868 120),(R Z6712 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u8 Z309 8),(R (R (R Z4177 u14 14) u60 60) u78 78),(R (R Z7699 u92 92) u116 116),(R u8 Z309 8)⟩,⟨Z1402,Z5335,Z1402,Z1402⟩,⟨Z2235,(R Z6076 u108 108),Z2235,Z2235⟩,⟨Z3034,Z6950,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4568,(R Z7800 u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5451 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6274,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3302,(R Z7101 u116 116),Z3302,Z3302⟩⟩,⟨⟨Z969,(R (R Z5106 u14 14) u78 78),Z969,Z969⟩,⟨Z1826,(R Z5605 u60 60),Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6538,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,(R Z7265 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R Z7539 u108 108),(R u1 Z100 1)⟩,⟨Z1200,(R Z5200 u103 103),Z1200,Z1200⟩,⟨(R u120 Z2070 120),Z5958,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2939 113),Z6771,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4232,Z7733,(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5360 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2297 45),Z6115,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z6995 u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u80 Z758 80),Z4704,(R Z7830 u108 108),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2477 80),Z6372,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3326,Z7137,Z3326,Z3326⟩⟩,⟨⟨Z993,(R (R (R Z5124 u14 14) u60 60) u78 78),Z993,Z993⟩,⟨Z1857,Z5673,Z1857,Z1857⟩,⟨(R Z2651 u56 56),(R Z6574 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3644,Z7310,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R Z7355 u108 108),(R u1 Z11 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5146 u14 14) u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1943,(R Z5740 u60 60),Z1943,Z1943⟩,⟨Z2768,Z6624,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4130 u14 14) u78 78),(R Z7585 u92 92),(R u76 Z181 76)⟩,⟨Z1311,(R Z5274 u60 60),Z1311,Z1311⟩,⟨Z2170,(R Z6006 u116 116),Z2170,Z2170⟩,⟨Z2990,(R Z6849 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z501 76),Z4314,(R Z7756 u116 116),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),(R (R Z5394 u60 60) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6164,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,Z7029,Z3202,Z3202⟩⟩,⟨⟨Z905,(R (R Z5076 u14 14) u78 78),Z905,Z905⟩,⟨Z1759,Z5536,Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R Z7383 u116 116),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),(R (R Z5164 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1971,(R Z5787 u60 60),Z1971,Z1971⟩,⟨Z2807,(R Z6668 u116 116),Z2807,Z2807⟩⟩,⟨⟨Z292,(R (R Z4155 u14 14) u78 78),(R Z7620 u116 116),Z292⟩,⟨(R Z1359 u92 92),Z5316,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2198,Z6048,Z2198,Z2198⟩,⟨(R Z3020 u60 60),Z6892,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4452,(R (R Z7781 u64 64) u108 108),(R u76 Z545 76)⟩,⟨(R Z1552 u78 78),(R Z5423 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2385 45),Z6228,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z7082,Z3263,Z3263⟩⟩,⟨⟨Z932,(R (R Z5093 u14 14) u78 78),Z932,Z932⟩,⟨(R Z1813 u103 103),Z5571,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R (R Z7241 u92 92) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R Z7519 u92 92),(R u65 Z66 65)⟩,⟨(R u24 Z1155 24),(R (R Z5185 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨(R u120 (R Z2887 u116 116) 120),(R Z6724 u108 108),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z343,(R (R Z4184 u14 14) u78 78),(R (R Z7705 u92 92) u108 108),Z343⟩,⟨(R Z1408 u92 92),Z5341,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2239 u108 108),Z6084,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3041,(R Z6958 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4584,(R Z7805 u116 116),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1592 93),Z5458,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2446,Z6288,Z2446,Z2446⟩,⟨Z3306,(R Z7119 u92 92),Z3306,Z3306⟩⟩,⟨⟨Z979,(R (R Z5110 u14 14) u78 78),Z979,Z979⟩,⟨Z1830,(R Z5614 u60 60),Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R Z6546 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,(R (R Z7272 u108 108) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z7543,(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5211,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u45 Z2084 45),Z5966,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,(R Z6800 u116 116),Z2964,Z2964⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4266,Z7737,(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1472 29),Z5367,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R Z6128 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u116 116),(R Z7002 u108 108),(R (R (R Z3103 u92 92) u108 108) u116 116),(R (R (R Z3103 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5059 u14 14) u78 78),Z7844,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5507 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6380 u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,(R Z7145 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z997,(R (R Z5128 u14 14) u78 78),Z997,Z997⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5699 u60 60),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2682 49),Z6582,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3668,(R Z7314 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7363 u108 108),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z5150 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1951,(R Z5751 u60 60),Z1951,Z1951⟩,⟨(R u120 Z2772 120),(R Z6634 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z194,(R (R Z4135 u14 14) u78 78),(R Z7591 u116 116),Z194⟩,⟨Z1327,(R Z5286 u103 103),Z1327,Z1327⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z2994,(R Z6857 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z531,Z4334,(R Z7767 u64 64),Z531⟩,⟨Z1500,Z5401,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6184,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,Z7044,Z3208,Z3208⟩⟩,⟨⟨Z920,(R (R (R Z5080 u14 14) u78 78) u103 103),Z920,Z920⟩,⟨Z1763,Z5541,Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6430,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z7202,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7395,(R u1 Z38 1)⟩,⟨Z1128,(R (R (R (R Z5169 u14 14) u60 60) u78 78) u103 103),Z1128,Z1128⟩,⟨Z1975,(R Z5799 u60 60),Z1975,Z1975⟩,⟨(R u120 Z2815 120),Z6680,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4163 u14 14) u78 78),(R Z7689 u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨Z1369,(R Z5324 u60 60),Z1369,Z1369⟩,⟨Z2211,(R Z6060 u92 92),Z2211,Z2211⟩,⟨(R Z3024 u60 60),Z6896,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z550,(R Z4544 u60 60),(R Z7785 u116 116),Z550⟩,⟨(R u29 Z1556 29),Z5430,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R Z6250 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3294,Z7087,Z3294,Z3294⟩⟩,⟨⟨Z941,(R (R Z5097 u14 14) u78 78),Z941,Z941⟩,⟨Z1818,(R Z5578 u60 60),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6514 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7248,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7524 u108 108),(R u65 Z70 65)⟩,⟨Z1191,(R (R Z5192 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u8 Z2037 8),Z5883,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z6735,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4195,(R (R Z7713 u92 92) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1412,(R Z5349 u60 60),Z1412,Z1412⟩,⟨Z2244,Z6096,Z2244,Z2244⟩,⟨Z3045,Z6966,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4592 u103 103),(R (R Z7818 u108 108) u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5464,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6358 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3313,(R Z7126 u92 92),Z3313,Z3313⟩⟩,⟨⟨Z984,(R (R Z5115 u14 14) u78 78),Z984,Z984⟩,⟨Z1834,(R Z5625 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,(R (R Z7277 u64 64) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z7547 u108 108),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5221,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 Z2116 109),Z5978,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2975,(R Z6811 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z440 65),Z4274,(R Z7742 u116 116),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z5373,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6136,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7009 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5063 u14 14) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1729,Z5522,Z1729,Z1729⟩,⟨(R u49 Z2496 49),Z6388,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R (R Z7152 u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5132 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1894,Z5710,Z1894,Z1894⟩,⟨(R u113 Z2719 113),Z6592,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3680,(R Z7321 u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7370 u108 108),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z5765 u60 60) u103 103),Z1960,Z1960⟩,⟨(R u120 Z2776 120),(R Z6648 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4140 u14 14) u78 78),(R Z7605 u108 108),(R u65 Z227 65)⟩,⟨Z1350,(R Z5295 u60 60),Z1350,Z1350⟩,⟨(R Z2186 u108 108),Z6024,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,(R (R Z6868 u64 64) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z536 u12 12),Z4380,Z7772,(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),(R Z5409 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6200,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),Z7054,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z924,(R (R (R Z5085 u14 14) u60 60) u78 78),Z924,Z924⟩,⟨Z1786,Z5549,Z1786,Z1786⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R Z7209 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R Z7494 u108 108),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5175 u14 14) u60 60) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R Z5814 u60 60),Z1987,Z1987⟩,⟨(R u120 Z2822 120),Z6684,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4168 u14 14) u78 78),(R Z7694 u92 92),(R u8 Z302 8)⟩,⟨Z1382,Z5329,Z1382,Z1382⟩,⟨Z2230,Z6068,Z2230,Z2230⟩,⟨Z3030,(R Z6911 u116 116),Z3030,Z3030⟩⟩,⟨⟨Z556,(R Z4559 u103 103),(R Z7795 u64 64),Z556⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6260,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3298 120),Z7093,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z960,(R (R Z5102 u14 14) u78 78),Z960,Z960⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6528 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3582,(R Z7258 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,(R Z7533 u116 116),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5196,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u8 Z2048 8),(R Z5926 u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2927 113),Z6740,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4219,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1424,Z5353,Z1424,Z1424⟩,⟨(R Z2264 u12 12),Z6106,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3049,(R (R Z6991 u64 64) u92 92),Z3049,Z3049⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4639 u60 60) u103 103),(R (R (R Z7822 u64 64) u108 108) u116 116),(R Z747 u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5481 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u80 Z2470 80),Z6366,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3320,(R Z7130 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z989,(R (R (R Z5119 u14 14) u78 78) u103 103),Z989,Z989⟩,⟨Z1838,(R Z5660 u60 60),Z1838,Z1838⟩,⟨(R Z2626 u116 116),(R Z6566 u64 64),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3637,Z7285,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R Z7554 u116 116),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z5232 u60 60),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5990,Z2133,Z2133⟩,⟨Z2982,(R (R Z6832 u92 92) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z455,(R Z4281 u103 103),(R (R Z7748 u108 108) u116 116),Z455⟩,⟨(R u93 Z1488 93),Z5377,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R Z6144 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7015 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5067 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u49 Z2502 49),(R Z6400 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3392,(R Z7156 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z1005,(R (R Z5137 u14 14) u78 78),Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z5718,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R Z6604 u108 108),Z2742,Z2742⟩,⟨Z3691,Z7327,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7350 u92 92),(R u1 Z5 1)⟩,⟨Z1018,(R (R Z5142 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1937,(R Z5735 u60 60),Z1937,Z1937⟩,⟨(R u120 Z2762 120),Z6614,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4126 u14 14) u78 78),(R Z7579 u92 92),(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),(R Z5260 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,Z6000,Z2152,Z2152⟩,⟨Z2987,(R Z6842 u116 116),Z2987,Z2987⟩⟩,⟨⟨Z495,Z4294,(R (R Z7753 u64 64) u108 108),Z495⟩,⟨(R u93 Z1493 93),(R Z5387 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z7024 u116 116),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5073 u14 14) u78 78),Z883,Z883⟩,⟨Z1753,Z5533,Z1753,Z1753⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3422,Z7174,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7379 u108 108),(R u65 Z29 65)⟩,⟨Z1095,(R (R Z5160 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1967,(R Z5776 u60 60),Z1967,Z1967⟩,⟨Z2785,(R Z6658 u116 116),Z2785,Z2785⟩⟩,⟨⟨Z247,(R (R Z4148 u14 14) u78 78),(R Z7614 u108 108),Z247⟩,⟨(R Z1355 u92 92),Z5313,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2192,Z6036,Z2192,Z2192⟩,⟨Z3016,Z6887,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z542 76),Z4404,(R Z7777 u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1531 93),Z5417,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6216,Z2382,Z2382⟩,⟨Z3259,(R Z7061 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z929,(R (R Z5090 u14 14) u78 78),Z929,Z929⟩,⟨Z1800,(R Z5565 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z6498 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R Z7238 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R Z7514 u92 92),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),(R (R Z5181 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,(R (R Z5836 u60 60) u103 103),Z1999,Z1999⟩,⟨(R u120 Z2869 120),Z6713,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z310 8),(R (R (R Z4179 u14 14) u60 60) u78 78),(R Z7700 u92 92),(R u8 Z310 8)⟩,⟨Z1404,(R Z5337 u60 60),Z1404,Z1404⟩,⟨(R Z2236 u108 108),(R Z6078 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3035,Z6951,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z593 76),Z4572,(R Z7801 u108 108),(R u76 Z593 76)⟩,⟨(R u93 Z1583 93),Z5454,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6276,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3303,Z7105,Z3303,Z3303⟩⟩,⟨⟨Z970,(R (R (R Z5107 u14 14) u78 78) u103 103),Z970,Z970⟩,⟨Z1827,Z5607,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6540,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,(R Z7266 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R Z7540 u116 116),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),(R Z5205 u60 60),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u120 Z2073 120),Z5960,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2942,(R Z6795 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z366 8),(R Z4243 u60 60),(R Z7734 u108 108),(R u8 Z366 8)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5363,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2299 45),Z6118,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3100 u92 92) u116 116),Z6996,(R (R Z3100 u92 92) u116 116),(R (R Z3100 u92 92) u116 116)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4728 u60 60),(R (R Z7831 u64 64) u108 108),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2481 80),(R Z6374 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3328,(R Z7138 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5125 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5690 u60 60),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2652 u60 60),(R Z6576 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3647,Z7311,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R Z7356 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z5147 u14 14) u78 78),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1945,Z5742,Z1945,Z1945⟩,⟨Z2769,(R Z6628 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4131 u14 14) u78 78),(R (R Z7587 u64 64) u92 92),(R u76 Z182 76)⟩,⟨Z1321,Z5276,Z1321,Z1321⟩,⟨Z2171,(R Z6008 u116 116),Z2171,Z2171⟩,⟨Z2991,(R Z6850 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z505,Z4316,(R Z7757 u116 116),Z505⟩,⟨(R u93 Z1497 93),Z5397,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6172,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R Z7030 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z906,(R (R Z5077 u14 14) u78 78),Z906,Z906⟩,⟨Z1760,Z5537,Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R Z6424 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3428,(R Z7181 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R Z7385 u116 116),Z35⟩,⟨(R u24 Z1111 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1972,(R Z5790 u103 103),Z1972,Z1972⟩,⟨(R Z2808 u56 56),(R (R Z6672 u64 64) u116 116),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4156 u14 14) u78 78),(R (R Z7622 u64 64) u116 116),(R (R Z294 u72 72) u78 78)⟩,⟨Z1360,Z5317,Z1360,Z1360⟩,⟨Z2199,Z6050,Z2199,Z2199⟩,⟨(R Z3021 u60 60),Z6893,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4471,(R Z7782 u116 116),(R u76 Z546 76)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R Z6232 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3291,(R Z7084 u92 92),Z3291,Z3291⟩⟩,⟨⟨Z933,(R (R (R Z5094 u14 14) u78 78) u103 103),Z933,Z933⟩,⟨(R Z1814 u103 103),Z5572,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R (R Z7242 u92 92) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R (R Z7521 u64 64) u92 92),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),(R (R Z5186 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2032,Z5852,Z2032,Z2032⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z6725 u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4187 u14 14) u78 78),(R (R Z7706 u92 92) u116 116),(R Z347 u72 72)⟩,⟨(R Z1409 u92 92),Z5342,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2240 u108 108),Z6086,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,Z6961,Z3042,Z3042⟩⟩,⟨⟨Z618,Z4587,(R (R Z7807 u64 64) u116 116),Z618⟩,⟨(R u93 Z1593 93),Z5459,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),(R Z6292 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u120 Z3307 120),(R Z7120 u92 92),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z980,(R (R (R Z5112 u14 14) u60 60) u78 78),Z980,Z980⟩,⟨Z1831,Z5615,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z6548 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R Z7273 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,Z7544,(R u65 Z115 65)⟩,⟨(R u24 Z1212 24),Z5213,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2089 45),Z5968,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2965,Z6803,Z2965,Z2965⟩⟩,⟨⟨Z406,Z4270,Z7738,Z406⟩,⟨(R u29 Z1475 29),Z5368,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u116 116),(R Z7003 u116 116),(R (R (R Z3104 u92 92) u108 108) u116 116),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5060 u14 14) u78 78),Z7846,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6382,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,(R Z7146 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z998,(R (R Z5129 u14 14) u78 78),Z998,Z998⟩,⟨(R (R Z1870 u108 108) u116 116),Z5701,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u49 Z2693 49),Z6584,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3672,Z7315,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7364 u116 116),(R u65 Z21 65)⟩,⟨(R u29 Z1051 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1954,(R Z5753 u103 103),Z1954,Z1954⟩,⟨(R u120 Z2773 120),(R Z6636 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4136 u14 14) u78 78),(R Z7598 u108 108),(R u1 Z201 1)⟩,⟨Z1341,(R (R Z5289 u60 60) u103 103),Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z6016,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z6861,Z2995,Z2995⟩⟩,⟨⟨(R Z533 u12 12),Z4336,(R Z7769 u108 108),(R Z533 u12 12)⟩,⟨(R u29 Z1501 29),Z5402,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z6190 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z7046 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z921,(R (R Z5081 u14 14) u78 78),Z921,Z921⟩,⟨Z1765,(R Z5543 u103 103),Z1765,Z1765⟩,⟨Z2522,Z6432,Z2522,Z2522⟩,⟨Z3463,Z7206,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R Z7490 u92 92),(R u1 Z39 1)⟩,⟨Z1138,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1138,Z1138⟩,⟨Z1976,Z5800,Z1976,Z1976⟩,⟨(R u120 Z2817 120),Z6681,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4164 u14 14) u78 78),(R (R Z7690 u92 92) u108 108),(R Z298 u78 78)⟩,⟨Z1370,Z5325,Z1370,Z1370⟩,⟨Z2212,Z6062,Z2212,Z2212⟩,⟨Z3026,(R Z6900 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z551,Z4551,(R (R Z7786 u64 64) u116 116),Z551⟩,⟨(R u29 Z1557 29),Z5432,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2396 45),(R Z6252 u92 92),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u120 Z3295 120),(R Z7088 u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z957,(R (R (R Z5099 u14 14) u60 60) u78 78),Z957,Z957⟩,⟨Z1819,Z5579,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R Z6516 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,Z7249,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R Z7525 u116 116),(R u65 Z71 65)⟩,⟨Z1193,Z5193,Z1193,Z1193⟩,⟨(R u8 Z2039 8),Z5890,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z6737 u92 92),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4196,(R (R Z7714 u92 92) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1414,Z5350,Z1414,Z1414⟩,⟨Z2247,(R Z6098 u64 64),Z2247,Z2247⟩,⟨Z3046,(R Z6970 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4612 u60 60),(R (R Z7819 u108 108) u116 116),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u24 Z1611 24),(R Z5473 u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6360 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R (R Z7127 u64 64) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z985,(R (R Z5116 u14 14) u78 78),Z985,Z985⟩,⟨Z1835,(R (R Z5629 u60 60) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3632,(R Z7278 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R Z7550 u108 108),(R u65 Z125 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5224,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u109 Z2121 109),Z5980,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,(R Z6812 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),Z4275,Z7743,(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R Z5374 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7010 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5064 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5523,Z1730,Z1730⟩,⟨(R u49 Z2497 49),Z6392,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3355,(R Z7153 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5133 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1905 109),(R Z5714 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6596,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3682,Z7323,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7375,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R Z5766 u103 103),Z1962,Z1962⟩,⟨Z2777,(R (R Z6651 u64 64) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4143 u14 14) u78 78),(R Z7606 u116 116),(R u65 Z232 65)⟩,⟨Z1351,Z5296,Z1351,Z1351⟩,⟨Z2187,(R Z6026 u64 64),Z2187,Z2187⟩,⟨Z2999,(R Z6871 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z537 u12 12),Z4384,Z7773,(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6204,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),Z7055,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z925,(R (R Z5086 u14 14) u78 78),Z925,Z925⟩,⟨Z1788,Z5550,Z1788,Z1788⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z7218,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7495 u116 116),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1989,(R (R Z5820 u60 60) u103 103),Z1989,Z1989⟩,⟨Z2828,(R Z6688 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4170 u14 14) u78 78),(R (R Z7696 u64 64) u92 92),(R u8 Z304 8)⟩,⟨Z1383,Z5330,Z1383,Z1383⟩,⟨Z2231,Z6070,Z2231,Z2231⟩,⟨Z3031,Z6918,Z3031,Z3031⟩⟩,⟨⟨Z557,Z4563,(R (R Z7797 u108 108) u116 116),Z557⟩,⟨(R u29 Z1568 29),Z5443,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6264,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3299 120),(R Z7096 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z962,(R (R Z5103 u14 14) u78 78),Z962,Z962⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3585,(R Z7259 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3856,Z7534,(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z5197,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2051 u56 56),Z5935,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2928 113),(R Z6741 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4223 u103 103),(R (R Z7720 u92 92) u116 116),(R u8 Z357 8)⟩,⟨(R Z1434 u12 12),(R Z5355 u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6108,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3050,Z6992,Z3050,Z3050⟩⟩,⟨⟨(R Z748 u16 16),(R Z4647 u103 103),(R Z7823 u108 108),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5485 u60 60) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2471 80),Z6368,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3323,(R Z7131 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5120 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1845,Z5666,Z1845,Z1845⟩,⟨Z2644,(R Z6568 u64 64),Z2644,Z2644⟩,⟨Z3639,(R Z7291 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R (R Z7556 u64 64) u116 116),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z5234,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5992,Z2136,Z2136⟩,⟨Z2983,(R (R Z6833 u92 92) u116 116),Z2983,Z2983⟩⟩,⟨⟨Z459,Z4285,(R Z7749 u108 108),Z459⟩,⟨(R u93 Z1489 93),(R Z5379 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z6146 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R (R Z7016 u108 108) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5068 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R Z6406 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,(R Z7160 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z5138 u14 14) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨Z2743,(R Z6606 u116 116),Z2743,Z2743⟩,⟨Z3696,(R Z7343 u92 92),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7351 u92 92),(R u1 Z6 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5143 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1940,Z5737,Z1940,Z1940⟩,⟨(R u120 Z2763 120),Z6616,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4127 u14 14) u78 78),(R (R Z7581 u92 92) u108 108),(R u76 Z175 76)⟩,⟨Z1304,(R Z5265 u60 60),Z1304,Z1304⟩,⟨Z2156,(R Z6002 u108 108),Z2156,Z2156⟩,⟨Z2988,(R Z6847 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z499 76),Z4296,(R Z7754 u116 116),(R u76 Z499 76)⟩,⟨(R u93 Z1494 93),Z5389,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6156,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z7025 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z894,(R (R Z5074 u14 14) u78 78),Z894,Z894⟩,⟨Z1755,(R Z5534 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6416,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3424,Z7175,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7380 u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5162 u14 14) u60 60) u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨Z2787,(R Z6660 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4151 u14 14) u78 78),(R (R Z7617 u64 64) u108 108),(R u8 Z263 8)⟩,⟨(R Z1356 u92 92),Z5314,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2194,Z6038,Z2194,Z2194⟩,⟨Z3017,Z6888,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z543 76),Z4416,(R Z7778 u108 108),(R u76 Z543 76)⟩,⟨(R u93 Z1533 93),Z5420,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6220,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,(R Z7062 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z930,(R (R Z5091 u14 14) u78 78),Z930,Z930⟩,⟨Z1801,(R Z5569 u60 60),Z1801,Z1801⟩,⟨(R u49 Z2531 49),(R Z6500 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,(R Z7239 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R (R Z7515 u92 92) u108 108),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z5182 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2001,(R Z5840 u60 60),Z2001,Z2001⟩,⟨(R u120 Z2874 120),(R Z6720 u92 92),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z320,(R (R (R Z4180 u14 14) u60 60) u78 78),(R Z7702 u92 92),Z320⟩,⟨Z1406,Z5339,Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z6080 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3037,(R Z6952 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4579 u60 60),(R (R Z7802 u64 64) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6280,Z2435,Z2435⟩,⟨(R u120 Z3304 120),(R Z7106 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z971,(R (R Z5108 u14 14) u78 78),Z971,Z971⟩,⟨Z1828,(R Z5609 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z6542 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,Z7269,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,Z7541,(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5207,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5962,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2946,Z6798,Z2946,Z2946⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4252,(R Z7735 u116 116),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1468 29),(R Z5365 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6120,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7000 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z767,(R (R Z5057 u14 14) u78 78),(R Z7835 u116 116),Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5500 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u108 108),(R Z6376 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3331,(R Z7139 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5126 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1867 u116 116),Z5691,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6578 u116 116),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3649,Z7312,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,(R Z7361 u64 64),(R u1 Z18 1)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R Z5148 u14 14) u78 78),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1946,(R Z5744 u60 60),Z1946,Z1946⟩,⟨Z2770,(R (R Z6630 u108 108) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4132 u14 14) u78 78),Z7588,(R u76 Z187 76)⟩,⟨Z1322,(R Z5282 u60 60),Z1322,Z1322⟩,⟨Z2179,Z6010,Z2179,Z2179⟩,⟨Z2992,(R Z6855 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),Z4326,(R (R Z7758 u64 64) u116 116),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),Z5398,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6178,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,Z7039,Z3206,Z3206⟩⟩,⟨⟨Z907,(R (R Z5078 u14 14) u78 78),Z907,Z907⟩,⟨Z1761,(R Z5539 u60 60),Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z6426 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3430,(R Z7182 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R Z7386 u116 116),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨Z1973,(R (R Z5793 u60 60) u103 103),Z1973,Z1973⟩,⟨(R Z2809 u56 56),Z6674,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7625,(R (R Z295 u72 72) u78 78)⟩,⟨Z1366,Z5318,Z1366,Z1366⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R Z3022 u60 60),(R Z6894 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4483 u103 103),(R Z7783 u116 116),(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),Z6240,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u120 Z3292 120),Z7085,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z934,(R (R Z5095 u14 14) u78 78),Z934,Z934⟩,⟨Z1815,(R Z5574 u60 60),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z6510 u92 92) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R Z7245 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,Z7522,(R u65 Z68 65)⟩,⟨Z1167,(R (R (R Z5190 u14 14) u60 60) u78 78),Z1167,Z1167⟩,⟨(R u8 Z2034 8),(R Z5854 u60 60),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z6730 u64 64),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4188 u14 14) u78 78),(R Z7709 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1410 u92 92),Z5345,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2241,Z6088,Z2241,Z2241⟩,⟨Z3043,Z6962,Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4588,Z7810,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5461 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2457 u16 16),Z6350,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u120 Z3308 120),(R (R Z7121 u92 92) u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z981,(R (R Z5113 u14 14) u78 78),Z981,Z981⟩,⟨Z1832,Z5616,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3618,(R Z7274 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7545 u64 64),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5214 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 Z2110 109),Z5974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R Z6807 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4272,(R Z7740 u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),(R Z5370 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7004,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5061 u14 14) u78 78),(R Z7848 u64 64),(R u80 Z813 80)⟩,⟨Z1723,Z5511,Z1723,Z1723⟩,⟨(R u49 Z2493 49),Z6384,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3341,Z7150,Z3341,Z3341⟩⟩,⟨⟨Z999,(R (R (R Z5130 u14 14) u78 78) u103 103),Z999,Z999⟩,⟨Z1871,(R Z5706 u60 60),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,Z7317,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7365,(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R Z5761 u103 103),Z1956,Z1956⟩,⟨(R u120 Z2774 120),(R Z6640 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4137 u14 14) u78 78),(R Z7599 u116 116),(R u65 Z221 65)⟩,⟨Z1342,(R Z5290 u103 103),Z1342,Z1342⟩,⟨(R Z2184 u108 108),Z6018,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,(R Z6862 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R Z534 u12 12),(R Z4338 u103 103),(R Z7770 u116 116),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),(R Z5405 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z6192 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,(R Z7047 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z922,(R (R Z5082 u14 14) u78 78),Z922,Z922⟩,⟨Z1770,Z5544,Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z7207,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7492,(R u1 Z40 1)⟩,⟨Z1139,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨Z1983,(R Z5804 u60 60),Z1983,Z1983⟩,⟨(R u120 Z2818 120),Z6682,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4165 u14 14) u78 78),(R (R Z7691 u92 92) u116 116),(R (R Z299 u72 72) u78 78)⟩,⟨Z1376,Z5326,Z1376,Z1376⟩,⟨Z2215,Z6064,Z2215,Z2215⟩,⟨Z3028,(R Z6906 u92 92),Z3028,Z3028⟩⟩,⟨⟨Z554,Z4552,Z7789,Z554⟩,⟨(R u29 Z1565 29),Z5433,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),Z6256,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3296,(R Z7089 u116 116),Z3296,Z3296⟩⟩,⟨⟨Z958,(R (R Z5100 u14 14) u78 78),Z958,Z958⟩,⟨Z1820,(R Z5585 u60 60),Z1820,Z1820⟩,⟨(R Z2574 u116 116),(R Z6520 u92 92),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3575,(R Z7250 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3850,Z7531,Z88⟩,⟨Z1194,Z5194,Z1194,Z1194⟩,⟨(R u8 Z2043 8),Z5898,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u49 Z2895 49),Z6738,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4199,(R (R Z7715 u92 92) u108 108),(R Z352 u103 103)⟩,⟨Z1415,Z5351,Z1415,Z1415⟩,⟨Z2253,(R Z6100 u64 64),Z2253,Z2253⟩,⟨Z3047,(R Z6982 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z724,(R Z4623 u103 103),(R (R Z7820 u108 108) u116 116),Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5478 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6362,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩,⟨⟨Z986,(R (R Z5117 u14 14) u78 78),Z986,Z986⟩,⟨Z1836,(R Z5635 u60 60),Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,(R Z7280 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R Z7551 u64 64) u108 108),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R Z5986 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6815,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4276,Z7745,(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z5375,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7011,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R Z5524 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2498 49),Z6396,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3357,(R Z7154 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z1003,(R (R (R Z5135 u14 14) u60 60) u78 78),Z1003,Z1003⟩,⟨(R u109 Z1906 109),Z5716,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z6600 u64 64),Z2731,Z2731⟩,⟨Z3684,(R Z7325 u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7376 u64 64),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,(R Z5767 u103 103),Z1963,Z1963⟩,⟨Z2778,(R (R Z6652 u64 64) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4144 u14 14) u78 78),Z7609,(R u65 Z233 65)⟩,⟨Z1352,Z5302,Z1352,Z1352⟩,⟨(R Z2188 u108 108),(R Z6028 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3011,(R (R Z6873 u64 64) u116 116),Z3011,Z3011⟩⟩,⟨⟨Z538,Z4388,Z7774,Z538⟩,⟨(R u93 Z1527 93),Z5411,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),(R Z6208 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R Z7057 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z926,(R (R Z5087 u14 14) u78 78),Z926,Z926⟩,⟨Z1789,(R Z5556 u60 60),Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R Z6448 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R Z7220 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7498,(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R (R Z5177 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1994,(R Z5821 u103 103),Z1994,Z1994⟩,⟨Z2831,Z6692,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4171 u14 14) u78 78),(R Z7697 u92 92),(R u8 Z305 8)⟩,⟨Z1386,(R Z5332 u103 103),Z1386,Z1386⟩,⟨Z2232,Z6072,Z2232,Z2232⟩,⟨Z3032,(R Z6926 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z558,Z4564,(R Z7798 u108 108),Z558⟩,⟨(R u29 Z1569 29),Z5444,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),(R Z6268 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3300,Z7099,Z3300,Z3300⟩⟩,⟨⟨Z967,(R (R Z5104 u14 14) u78 78),Z967,Z967⟩,⟨Z1824,Z5599,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6534,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3586,Z7262,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,Z7536,(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z5198,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2067,Z5954,Z2067,Z2067⟩,⟨(R u113 Z2933 113),(R Z6742 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4227,(R (R (R Z7722 u64 64) u92 92) u116 116),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5357,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6113,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3051,Z6993,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z755 80),Z4652,(R Z7825 u108 108),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5491 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2475,Z6370,Z2475,Z2475⟩,⟨Z3324,Z7134,Z3324,Z3324⟩⟩,⟨⟨Z991,(R (R Z5121 u14 14) u78 78),Z991,Z991⟩,⟨Z1848,(R Z5669 u60 60),Z1848,Z1848⟩,⟨(R (R Z2649 u56 56) u60 60),Z6570,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3641,Z7307,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7559,(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z5236,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨Z2984,Z6839,Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z4288,(R Z7750 u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z5380,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z6148 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),(R Z7017 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5070 u14 14) u60 60) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R Z5529 u60 60),Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R Z6408 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,(R (R Z7162 u64 64) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5139 u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1930,(R Z5725 u103 103),Z1930,Z1930⟩,⟨Z2752,(R Z6608 u116 116),Z2752,Z2752⟩,⟨Z3710,(R Z7344 u92 92),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7353,(R u1 Z9 1)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z5145 u14 14) u60 60) u78 78),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1941,Z5738,Z1941,Z1941⟩,⟨(R u120 Z2764 120),Z6620,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4128 u14 14) u78 78),(R (R Z7582 u92 92) u116 116),(R u76 Z176 76)⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨Z2159,(R Z6004 u108 108),Z2159,Z2159⟩,⟨Z2989,Z6848,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z500 76),Z4309,(R Z7755 u116 116),(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),(R Z5392 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6160,Z2329,Z2329⟩,⟨Z3195,(R (R Z7026 u64 64) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z904,(R (R Z5075 u14 14) u78 78),Z904,Z904⟩,⟨Z1756,Z5535,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6418,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3425,(R Z7177 u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7382 u64 64) u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),(R (R Z5163 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z5778,Z1969,Z1969⟩,⟨Z2801,(R Z6664 u116 116),Z2801,Z2801⟩⟩,⟨⟨Z283,(R (R Z4152 u14 14) u78 78),(R Z7619 u116 116),Z283⟩,⟨(R Z1357 u92 92),Z5315,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2197,Z6046,Z2197,Z2197⟩,⟨Z3018,Z6891,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z544 76),Z4429,(R Z7779 u108 108),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),Z5422,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6224,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3261,Z7066,Z3261,Z3261⟩⟩,⟨⟨Z931,(R (R Z5092 u14 14) u78 78),Z931,Z931⟩,⟨(R Z1812 u103 103),Z5570,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6504 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R Z7240 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R (R Z7516 u92 92) u116 116),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z5184 u14 14) u60 60) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2002,Z5841,Z2002,Z2002⟩,⟨(R u120 Z2880 120),Z6723,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z340,(R (R Z4183 u14 14) u78 78),(R Z7703 u92 92),Z340⟩,⟨(R Z1407 u92 92),Z5340,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2238 u108 108),Z6082,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3038,Z6954,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4580 u60 60),(R Z7804 u116 116),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2440,Z6284,Z2440,Z2440⟩,⟨(R u120 Z3305 120),(R Z7118 u92 92),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z972,(R (R Z5109 u14 14) u78 78),Z972,Z972⟩,⟨Z1829,Z5611,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R Z6544 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,(R Z7271 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,Z7542,(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5208,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨Z2953,(R Z6799 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4254,Z7736,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1471 29),Z5366,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),(R Z6126 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u116 116),Z7001,(R (R (R Z3102 u92 92) u108 108) u116 116),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z776,(R (R Z5058 u14 14) u78 78),(R (R Z7841 u64 64) u116 116),Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6378 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5127 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5695 u60 60),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6580 u116 116),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3651,(R Z7313 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z7362,(R u65 Z19 65)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z5149 u14 14) u78 78) u103 103),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1948,(R Z5750 u60 60),Z1948,Z1948⟩,⟨(R u120 Z2771 120),(R (R Z6632 u108 108) u116 116),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4134 u14 14) u78 78),(R Z7590 u108 108),(R Z190 u72 72)⟩,⟨Z1323,Z5283,Z1323,Z1323⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨Z2993,(R Z6856 u108 108),Z2993,Z2993⟩⟩,⟨⟨Z512,Z4328,Z7761,Z512⟩,⟨(R u93 Z1499 93),(R Z5400 u60 60),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6180,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R Z7042 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z908,(R (R Z5079 u14 14) u78 78),Z908,Z908⟩,⟨Z1762,Z5540,Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R Z6428 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7185,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7390,(R u1 Z37 1)⟩,⟨Z1127,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1127,Z1127⟩,⟨Z1974,(R Z5795 u103 103),Z1974,Z1974⟩,⟨(R Z2810 u56 56),Z6676,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7688 u92 92),(R Z296 u72 72)⟩,⟨Z1368,Z5320,Z1368,Z1368⟩,⟨Z2210,(R Z6058 u92 92),Z2210,Z2210⟩,⟨(R Z3023 u60 60),(R Z6895 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z548 76),Z4516,(R Z7784 u116 116),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),Z5429,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z6244,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3293,Z7086,Z3293,Z3293⟩⟩,⟨⟨Z936,(R (R Z5096 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1817 u103 103),Z5576,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6512 u92 92) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R Z7247 u64 64) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,Z7523,(R u65 Z69 65)⟩,⟨Z1186,(R (R (R Z5191 u14 14) u60 60) u78 78),Z1186,Z1186⟩,⟨Z2035,(R Z5866 u60 60),Z2035,Z2035⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6732,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4194,(R (R (R Z7712 u92 92) u108 108) u116 116),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1411 u92 92),Z5347,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,⟨Z3044,(R Z6964 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4591 u103 103),(R Z7817 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z5463,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6352,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u120 Z3310 120),(R (R Z7122 u92 92) u116 116),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z983,(R (R Z5114 u14 14) u78 78),Z983,Z983⟩,⟨Z1833,(R Z5617 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,(R Z7275 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R (R Z7546 u108 108) u116 116),(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5219 u60 60),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 Z2115 109),Z5976,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2973,Z6810,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z434 65),Z4273,(R Z7741 u108 108),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z5372,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7008 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5062 u14 14) u78 78),(R Z7852 u64 64),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1725,Z5521,Z1725,Z1725⟩,⟨(R u49 Z2495 49),Z6386,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,(R Z7151 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5131 u14 14) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1873 45),(R Z5709 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z6588,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,Z7318,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7367,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5154 u14 14) u60 60) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R Z5762 u103 103),Z1957,Z1957⟩,⟨(R u120 Z2775 120),(R Z6644 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4139 u14 14) u78 78),Z7602,(R u65 Z226 65)⟩,⟨Z1343,(R Z5291 u103 103),Z1343,Z1343⟩,⟨(R Z2185 u108 108),Z6020,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R (R Z6863 u108 108) u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z535 u12 12),(R Z4340 u103 103),Z7771,(R Z535 u12 12)⟩,⟨(R u29 Z1505 29),Z5407,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6196,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3232 u64 64),Z7050,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z923,(R (R Z5083 u14 14) u78 78),Z923,Z923⟩,⟨Z1772,Z5545,Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7208 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z7493,(R u1 Z41 1)⟩,⟨Z1140,(R (R Z5173 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1984,Z5809,Z1984,Z1984⟩,⟨(R u120 Z2820 120),Z6683,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z300,(R (R Z4167 u14 14) u78 78),(R Z7692 u92 92),Z300⟩,⟨Z1380,Z5328,Z1380,Z1380⟩,⟨Z2229,Z6066,Z2229,Z2229⟩,⟨Z3029,(R Z6910 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z555,Z4555,Z7794,Z555⟩,⟨(R u29 Z1566 29),(R Z5435 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6257,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3297,Z7091,Z3297,Z3297⟩⟩,⟨⟨Z959,(R (R Z5101 u14 14) u78 78),Z959,Z959⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨Z2575,(R Z6524 u92 92),Z2575,Z2575⟩,⟨Z3581,(R Z7251 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R Z7532 u108 108),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),Z5195,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u8 Z2045 8),Z5902,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2921 113),Z6739,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4215,(R (R Z7716 u92 92) u108 108),(R u8 Z354 8)⟩,⟨Z1418,Z5352,Z1418,Z1418⟩,⟨(R Z2263 u60 60),Z6102,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3048,(R Z6984 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R Z746 u16 16),(R Z4627 u103 103),(R (R Z7821 u108 108) u116 116),(R Z746 u16 16)⟩,⟨(R u80 Z1642 80),Z5480,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2469,Z6364,Z2469,Z2469⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩,⟨⟨Z988,(R (R Z5118 u14 14) u78 78),Z988,Z988⟩,⟨Z1837,(R Z5644 u60 60),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3635,(R (R Z7282 u64 64) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7552 u116 116),(R u65 Z127 65)⟩,⟨(R u29 Z1267 29),Z5229,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),(R Z5988 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,(R Z6831 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z4280,(R Z7747 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z5376,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R Z6142 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7014,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5066 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨(R u49 Z2500 49),(R Z6398 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3359,(R Z7155 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z1004,(R (R Z5136 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u109 Z1917 109),(R Z5717 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R Z6602 u108 108),Z2734,Z2734⟩,⟨Z3688,(R Z7326 u116 116),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7377 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,⟨Z2779,(R Z6654 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4146 u14 14) u78 78),(R (R Z7612 u108 108) u116 116),(R u65 Z239 65)⟩,⟨Z1353,(R Z5311 u60 60),Z1353,Z1353⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3012,Z6876,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z539 76),(R Z4391 u103 103),(R Z7775 u64 64),(R u76 Z539 76)⟩,⟨(R u93 Z1528 93),(R Z5415 u60 60),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z6212 u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z7059,Z3242,Z3242⟩⟩,⟨⟨Z927,(R (R Z5088 u14 14) u78 78),Z927,Z927⟩,⟨Z1791,(R Z5560 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2528 49),(R Z6494 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,(R Z7221 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R Z7500 u64 64),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R (R Z5178 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,(R (R Z5825 u60 60) u103 103),Z1996,Z1996⟩,⟨(R Z2839 u103 103),(R Z6708 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4172 u14 14) u78 78),(R (R Z7698 u92 92) u108 108),(R u8 Z308 8)⟩,⟨Z1401,Z5334,Z1401,Z1401⟩,⟨Z2233,(R Z6074 u108 108),Z2233,Z2233⟩,⟨Z3033,Z6946,Z3033,Z3033⟩⟩,⟨⟨Z564,Z4565,(R Z7799 u108 108),Z564⟩,⟨(R u93 Z1580 93),Z5447,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),(R Z6272 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u120 Z3301 120),(R Z7100 u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z968,(R (R Z5105 u14 14) u78 78),Z968,Z968⟩,⟨Z1825,(R Z5600 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6536,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,(R Z7264 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,Z7537,(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5199,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2068 120),Z5956,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2934 113),(R Z6747 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4231,(R Z7725 u92 92),(R u24 (R u8 Z363 8) 24)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5358,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6114,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3079,(R Z6994 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u80 Z757 80),Z4702,(R (R Z7826 u64 64) u108 108),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),Z6371,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,(R Z7136 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z992,(R (R Z5122 u14 14) u78 78),Z992,Z992⟩,⟨Z1851,Z5671,Z1851,Z1851⟩,⟨(R (R Z2650 u56 56) u60 60),Z6572,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3642,(R Z7309 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4123 u14 14) u78 78),(R Z7565 u64 64),Z139⟩,⟨(R u93 Z1292 93),(R Z5250 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z5996,Z2150,Z2150⟩,⟨Z2985,Z6840,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z488 76),Z4289,(R Z7751 u108 108),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z5381,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6150,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),(R Z7019 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5071 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5531,Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,Z7165,Z3417,Z3417⟩⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1931,(R (R Z5729 u60 60) u103 103),Z1931,Z1931⟩,⟨Z2754,Z6610,Z2754,Z2754⟩,⟨Z3716,(R (R Z7346 u92 92) u108 108),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36889 ok36889)
