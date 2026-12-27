import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 7527136358968959959068) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 16845930564) (lf 130306155323589) (lf 130306155323589)) (lf 7584194641)) (node (node (lf 109962438189190) (lf 864790095440904244) (lf 109962438189190) (lf 109962438189190)) (node (lf 103916265447589) (lf 8855337969871575646252) (lf 103916265447589) (lf 103916265447589)) (node (lf 778315) (lf 9127378952) (lf 778315) (lf 778315)) (lf 135255501242552)) (node (node (lf 14429905047) (lf 94568469331996) (lf 14429905047) (lf 14429905047)) (node (lf 516147) (lf 963875879145603136) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 972868788909555732) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 96218610196615) (lf 123157516910646) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 1130511268139532302) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 11140644902) (lf 16040943787) (lf 16040943787)) (lf 3195245))) (node (node (node (lf 1597579) (lf 810733699330375708) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 7084324435803647606824) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 138004280311912) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 112711552966797) (lf 900827140072210486) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 819750795330633774) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 6789140486433576091660) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703836)) (node (node (lf 10478164998020038606868) (lf 100066832859176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 9372026963314640552008) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 972891878654083092) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 31338833174565) (lf 131954818023496) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 1130534358286712852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127639725) (lf 118760409710660) (lf 139104127639725) (lf 139104127639725)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 774711505823563816) (lf 10000343173) (lf 10000343173)) (node (lf 7583686701) (lf 900812290088566824) (lf 7583686701) (lf 7583686701)) (node (lf 132506252353737) (lf 1130538762775740532) (lf 132506252353737) (lf 132506252353737)) (lf 69826975260759)) (node (node (lf 1171591) (lf 1144024269602144328) (lf 1171591) (lf 1171591)) (node (lf 135801968320663) (lf 864790090139303988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 6051198666989325418510) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139)) (node (node (lf 15101075613) (lf 11543412780) (lf 15101075613) (lf 15101075613)) (node (lf 12685058205) (lf 1130485978969063432) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 7231871364596804927524) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 7046897705) (lf 138552827412566) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035269) (lf 16845553686) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298226494919463764140) (lf 1062977062656868422) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13087506460))) (node (node (node (lf 4764917767) (lf 819749701120606252) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 8560027915313891016712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204310192311)) (node (node (lf 5704687637) (lf 138551552344148) (lf 5704687637) (lf 5704687637)) (node (lf 4362543145) (lf 7896125297933001785398) (lf 4362543145) (lf 4362543145)) (node (lf 942147) (lf 14496677902) (lf 942147) (lf 942147)) (lf 3244303)) (node (node (lf 95119098552453) (lf 139649654702126) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 1130494775330652172) (lf 12819292335) (lf 12819292335)) (node (lf 15638257865) (lf 107763145932836) (lf 15638257865) (lf 15638257865)) (lf 3375457)) (node (node (lf 8560118005452542083208) (lf 7527046286976412385308) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167996939) (lf 1130517868027969592) (lf 5167996939) (lf 5167996939)) (lf 16175194287) (lf 13087801408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912769148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 900805693018800156) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 138004279394374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192074449)) (node (node (lf 11476787339) (lf 918841538447507508) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 9298077842039919706156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 14496628744) (lf 1810635) (lf 1810635)) (lf 1040507)) (node (node (lf 3825393673) (lf 105563585773596) (lf 3825393673) (lf 3825393673)) (node (lf 94905178124558540946620442) (lf 9371909865326282195008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258149) (lf 7674674278363839266836) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 127004935774343) (lf 109964048269376) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 1130534357884059662) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792478797) (lf 127554489745446) (lf 68726792478797) (lf 68726792478797)) (lf 3285391))) (node (node (node (lf 1089541) (lf 878301993364799516) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 7379481348182792060968) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 2056408) (lf 62128917192777) (lf 62128917192777)) (lf 68727329415253)) (node (node (lf 918828892453707914) (lf 1135007169977540662) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 7527136368864564609070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 8560027917512914272268) (lf 8389369885) (lf 8389369885)) (lf 9335178535360133824700)) (node (node (lf 12684861589) (lf 11274977320) (lf 12684861589) (lf 12684861589)) (node (lf 8389140541) (lf 1144026463994544204) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 14496727060) (lf 15369543845) (lf 15369543845)) (lf 3440961)) (node (node (lf 2751782921) (lf 117661435084876) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 16845537300) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 8707800059272789360708) (lf 132507057823917) (lf 132507057823917)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 918826688060915747) (lf 11074117765) (lf 11074117765)) (node (lf 4362444841) (lf 9298059825442386935848) (lf 4362444841) (lf 4362444841)) (node (lf 16309215443) (lf 5534689829625983565832) (lf 16309215443) (lf 16309215443)) (lf 69826975031351)) (node (node (lf 1543675923) (lf 1008918477656555596) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8855337974269622157364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818512) (lf 6789140487533087719438) (lf 193520556818512) (lf 193520556818512)) (lf 3416479)) (node (node (lf 352291) (lf 138550008840236) (lf 352291) (lf 352291)) (node (lf 16980091037) (lf 74771488530440) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015)) (lf 3178833)) (node (node (lf 92919941079177) (lf 139653010145376) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1130511269750145062) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 14497218640) (lf 69826438324271) (lf 69826438324271)) (lf 13087637548))) (node (node (node (lf 11208302727) (lf 918841537910636588) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 7084369473998944649260) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254427492562) (lf 972868788104249352) (lf 135254427492562) (lf 135254427492562)) (lf 16577896633)) (node (node (lf 810733704834072708) (lf 1080981571400237142) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719529) (lf 1080963973643927606) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 7674521155976508391444) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 6641602578041397330052) (lf 112162266251316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 1130517865075179532) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 114360215797796) (lf 15638241481) (lf 15638241481)) (lf 3514795)) (node (node (lf 3154485291) (lf 8855220867485170778140) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 1130537659237564472) (lf 1925323) (lf 1925323)) (lf 16040911023) (lf 13691543628)))) (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 8855355975473992138780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 2056262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1085498367919587536)) (node (node (lf 9887797112474035109892) (lf 1008905279020490804) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6936804533563976614036) (lf 9298239971626505338924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 6789068428839538032652) (lf 2056395) (lf 2056395)) (lf 2056427)) (node (node (lf 153935386165268) (lf 117658213859356) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056381) (lf 918844280784126024) (lf 2056381) (lf 2056381)) (node (lf 7852564549) (lf 7674728321559367811092) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 127005875298439) (lf 123158187999296) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 1130493676355878932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792429645) (lf 107764488110136) (lf 68726792429645) (lf 68726792429645)) (lf 3277173))) (node (node (node (lf 4630585349) (lf 918841536836894748) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 8855247895680004816936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432137) (lf 1130538761970434152) (lf 14027432137) (lf 14027432137)) (lf 16443662517)) (node (node (lf 1215997189164187654) (lf 105558753960000) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 9298077843139431333934) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 8707691942095406694412) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902398014)) (node (node (lf 990895282651824268) (lf 138549740404776) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094009373) (lf 9298239989218691383372) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 8560027923010472411158) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 57727112241161) (lf 139651667968076) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 137998776188950) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590605) (lf 8707908145663846449220) (lf 139104127590605) (lf 139104127590605)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 107213658685480) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862459154472) (lf 9298077839840896450600) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327135043605) (lf 666607516339306504) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279)) (node (node (lf 12013707411) (lf 1144026466477916236) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 9298077846437966217268) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272273) (lf 8560027918612425900046) (lf 15101272273) (lf 15101272273)) (lf 3178761)) (node (node (lf 1400995) (lf 105564793733166) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 1130531058946473992) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960349040712) (lf 8560118002699601379364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424597)) (node (node (lf 128104447402121) (lf 6641584557038233780252) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1130531060959739942) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735787) (lf 15571026024) (lf 140203907735787) (lf 140203907735787)) (lf 12080144436))) (node (node (node (lf 1122313) (lf 1135001675037114412) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 9371765739143089799212) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272279) (lf 972878683709046792) (lf 15101272279) (lf 15101272279)) (lf 16443580633)) (node (node (lf 810733704834072708) (lf 1135030259721961539) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 900825484228100160) (lf 12953526453) (lf 12953526453)) (node (lf 1892547) (lf 738671707447132180) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 1130534357749841932) (lf 12953575609) (lf 12953575609)) (node (lf 132506789159081) (lf 1108004266595762212) (lf 132506789159081) (lf 132506789159081)) (lf 3228003)) (node (node (lf 11745452171) (lf 810733700471226396) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 138001863196740) (lf 42336231399437) (lf 42336231399437)) (lf 62129856946281) (lf 688195)))) (node (node (node (node (lf 1335431) (lf 774708756574732316) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1080949679992766492) (lf 1433647) (lf 1433647)) (node (lf 13960298638) (lf 1130534362313244752) (lf 13960298638) (lf 13960298638)) (lf 7986913395)) (node (node (lf 112711552835723) (lf 1144013272338382900) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 8855247898978539700270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 81373255860236) (lf 6510321741) (lf 6510321741)) (lf 14020088513050138345532)) (node (node (lf 221203) (lf 139648446742556) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 1135017065582329928) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 8486322021408760414342) (lf 112163608428616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649893058) (lf 1130517865612050452) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104396091627) (lf 14497022008) (lf 139104396091627) (lf 139104396091627)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1080971123422527516) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 8855256902879259574312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 16846258284) (lf 16174948553) (lf 16174948553)) (lf 16443547829)) (node (node (lf 11745222795) (lf 1144021520621748288) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 819754093865517108) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338135) (lf 114358605185036) (lf 6510338135) (lf 6510338135)) (lf 140204511772862)) (node (node (lf 12751913102) (lf 100067101294636) (lf 12751913102) (lf 12751913102)) (node (lf 12953559213) (lf 2056219) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 114359276273686) (lf 7449927751) (lf 7449927751)) (lf 3162439)) (node (node (lf 31338833158153) (lf 16912449620) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 1130533258909286422) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167116) (lf 1062963868517138502) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1597475))) (node (node (node (lf 4764803079) (lf 1134999476013858856) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 8855401018067335692328) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 945853788350218387) (lf 123158389325908) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825655849) (lf 7379562420672666271798) (lf 3825655849) (lf 3825655849)) (node (lf 827459) (lf 91268994875406) (lf 827459) (lf 827459)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 117659421818926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 1130538755527983112) (lf 12953575607) (lf 12953575607)) (node (lf 13282160193960348811304) (lf 882795691616272420) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539287)) (node (node (lf 128105521160329) (lf 756690504942682140) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296242312) (lf 1130538757541249062) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194343) (lf 16510550134) (lf 16175194343) (lf 16175194343)) (lf 13087719478))) (node (node (node (lf 92368171745412) (lf 900827139535339566) (lf 92368171745412) (lf 92368171745412)) (node (lf 93091568025198314593337364) (lf 8855301941074556616748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 972885280778911752) (lf 778333) (lf 778333)) (lf 135256306680024)) (node (node (lf 12282159251) (lf 1144052854756982908) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 7896125303430559924288) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 88859811084653856798556166) (lf 109963377180726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 738668406630473742) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 7674674288259443916838) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 3020251173) (lf 7084369465202851627036) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 1130537660042870852) (lf 59928551661581) (lf 59928551661581)) (lf 7584211049) (lf 14362001475))))) (node (node (node (node (node (lf 90117) (lf 16107462768) (lf 90117) (lf 90117)) (node (lf 90673421238057828838834188) (lf 8855301932278463594524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 138002668585030) (lf 114912724033677) (lf 114912724033677)) (lf 7584161873)) (node (node (lf 109962438189188) (lf 864790088998453300) (lf 109962438189188) (lf 109962438189188)) (node (lf 103916265447573) (lf 918828887621337132) (lf 103916265447573) (lf 103916265447573)) (node (lf 680011) (lf 972891877848776712) (lf 680011) (lf 680011)) (lf 134155989614776)) (node (node (lf 963870385950048390) (lf 95667980976156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 1080969471202066496) (lf 516123) (lf 516123)) (node (lf 7315726437) (lf 9002758786880050085908) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 127005338443943) (lf 131953610063926) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 137998239318030) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 114360350015526) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397))) (node (node (node (lf 1335443) (lf 878300893853155356) (lf 1335443) (lf 1335443)) (node (lf 7449468943) (lf 7379472340983537303592) (lf 7449468943) (lf 7449468943)) (node (lf 53331750395977) (lf 138004548747372) (lf 53331750395977) (lf 53331750395977)) (lf 16309182643)) (node (node (lf 774704907278172292) (lf 100066497560630) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 7896026214343152943150) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 7231862344203410636812) (lf 6241820701) (lf 6241820701)) (lf 1139548161054703804)) (node (node (lf 10478164998020038606860) (lf 105564391079976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 963882476215369804) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 8560226080294565445652) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 22542605918217) (lf 138551887888456) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504451858498) (lf 1130538756333289492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130307900154029) (lf 1062957271447289924) (lf 130307900154029) (lf 130307900154029)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 810740302842593320) (lf 11074084997) (lf 11074084997)) (node (lf 4362461225) (lf 7896107275837910876200) (lf 4362461225) (lf 4362461225)) (node (lf 1080987069898653896) (lf 16846323828) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 69826975260727)) (node (node (lf 11745222791) (lf 112161125466188) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 7896071253637961613364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 7674512145478718750734) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3219847)) (node (node (lf 15033958556) (lf 117659287601196) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 1130494775062216712) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 747687702794911780) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 7046766601) (lf 139652339056726) (lf 7046766601) (lf 7046766601)) (node (lf 114912455598217) (lf 1130511269615927332) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007367613317292) (lf 15570108486) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 810742496564248620) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 90169080578056) (lf 135804250415315) (lf 135804250415315)) (lf 9372058511608756486326)) (node (node (lf 46732801187861) (lf 139648916504660) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 8855355989767643299894) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 130851414065166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522835)) (node (node (lf 99517145063557) (lf 100067638165556) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564855) (lf 1130504670935449612) (lf 1564855) (lf 1564855)) (node (lf 15638257833) (lf 118758262226980) (lf 15638257833) (lf 15638257833)) (lf 3408225)) (node (node (lf 1044936279962468488) (lf 9371720694350722990108) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679563) (lf 138003206307896) (lf 1679563) (lf 1679563)) (lf 17114718443) (lf 13422362659)))) (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 8855337961075482624028) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 138004682096710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057856721)) (node (node (lf 909820592747806859) (lf 98966985932852) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413)) (lf 2072827)) (node (node (lf 3825377289) (lf 109961632350236) (lf 3825377289) (lf 3825377289)) (node (lf 1564861) (lf 9298239982621621616704) (lf 1564861) (lf 1564861)) (node (lf 7852630117) (lf 8560117993903508357140) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 100617059360903) (lf 112163071557696) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 1130537656418992142) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930637) (lf 129753513033766) (lf 68727060930637) (lf 68727060930637)) (lf 3482023))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 7379508369780556333096) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271052884082760) (lf 1130533264412213352) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 68727329169461)) (node (node (lf 7527046286980775231620) (lf 1135014320695902262) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 900815588623450158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 8707601870102859120652) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 14832345229) (lf 117659019165736) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 8855401037858544992332) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041038983332) (lf 6125057705276382412822) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506497)) (node (node (lf 7046766631) (lf 123158993305676) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 114362363281476) (lf 139104396091597) (lf 139104396091597)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 918826693899681832) (lf 13221601413) (lf 13221601413)) (node (lf 7583670313) (lf 9371846801737359360040) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 6124985639985762959368) (lf 14430134419) (lf 14430134419)) (lf 65427854778423)) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 918833285667848244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556802128) (lf 7231862345302922264590) (lf 193520556802128) (lf 193520556802128)) (lf 3514795)) (node (node (lf 417827) (lf 139649520484396) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 137997836664840) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 7231952429390097743908) (lf 16577781927) (lf 16577781927)) (lf 3211601)) (node (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 137999849930790) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438291503) (lf 8707908152260916215888) (lf 69826438291503) (lf 69826438291503)) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 94568939421740) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 7527091331768779194412) (lf 64324987412501) (lf 64324987412501)) (node (lf 118761685926038) (lf 8560036922513145774088) (lf 118761685926038) (lf 118761685926038)) (lf 16577798361)) (node (node (lf 85771907383428) (lf 1135024764781297750) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526455) (lf 9371954895824997842998) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 8559964871516177481748) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 8412526040113757855906) (lf 12080283700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2089151) (lf 138003205947404) (lf 2089151) (lf 2089151)) (node (lf 15638241449) (lf 1044953871812460580) (lf 15638241449) (lf 15638241449)) (lf 3539297)) (node (node (lf 11745468587) (lf 7084360458003596869660) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 1130538758749208632) (lf 1663115) (lf 1663115)) (lf 17114718383) (lf 13690830915)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 9298077833243826683932) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 138003206504528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507124990160)) (node (node (lf 9887797121270128132100) (lf 1135006073083625524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 137453719142602) (lf 666609715362562060) (lf 137453719142602) (lf 137453719142602)) (lf 2072701)) (node (node (lf 153935386165256) (lf 123155772080156) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564851) (lf 8855355999663247949896) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 972885281584218132) (lf 7852564517) (lf 7852564517)) (lf 3522869)) (node (node (lf 6715398561535624495238) (lf 131954281152576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 1130494775867523092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792429613) (lf 12348604472) (lf 68726792429613) (lf 68726792429613)) (lf 3309941))) (node (node (node (lf 1409392645) (lf 89620667334684) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 9297969753449839362088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 16846225512) (lf 15101206733) (lf 15101206733)) (lf 139104664576181)) (node (node (lf 148435076464646) (lf 963875884313002048) (lf 148435076464646) (lf 148435076464646)) (node (lf 101717107957911) (lf 1080959575597416494) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832738461) (lf 972885281047347212) (lf 14832738461) (lf 14832738461)) (lf 14093884496544365527102)) (node (node (lf 1237135) (lf 139649252048936) (lf 1237135) (lf 1237135)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 9076536757075279380502) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 3825541157) (lf 14362001492) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453641) (lf 1130517865746268182) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 127556503011396) (lf 139104127590573) (lf 139104127590573)) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 1008898686447255592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 9371864816135868874792) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 7674512142180183867400) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577880247)) (node (node (lf 14161191059) (lf 1144026468625399884) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9371864822732938641460) (lf 3825655861) (lf 3825655861)) (node (lf 123709823844560) (lf 9002749776382260445198) (lf 123709823844560) (lf 123709823844560)) (lf 3211529)) (node (node (lf 1466531) (lf 109962840309806) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 1130533257969762312) (lf 4228309039) (lf 4228309039)) (node (lf 13282160193960349040680) (lf 8707691955289546227748) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539285)) (node (node (lf 101716168319113) (lf 6715371533333206204444) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045380) (lf 1130533259983028262) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16175194347) (lf 15839461484) (lf 16175194347) (lf 16175194347)) (lf 13087703092))) (node (node (node (lf 4899282953) (lf 1144008874291871788) (lf 4899282953) (lf 4899282953)) (node (lf 64324987297813) (lf 7379562415175108132908) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 8560117987306438590472) (lf 14564384969) (lf 14564384969)) (lf 16443580601)) (node (node (lf 98966516703364) (lf 1144037459110920259) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416622761) (lf 8855337980866691924032) (lf 12416622761) (lf 12416622761)) (node (lf 1892515) (lf 972867689397911572) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 1130537656284774412) (lf 12953559225) (lf 12953559225)) (node (lf 15638012073) (lf 14496858148) (lf 15638012073) (lf 15638012073)) (lf 3260771)) (node (node (lf 15772016811) (lf 7896017197248293535772) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1130517868833275972) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946257) (lf 1597524)))) (node (node (node (node (lf 1597575) (lf 878296495806578716) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 1134992876326518812) (lf 7449468971) (lf 7449468971)) (node (lf 130855844003982) (lf 1130537660848177232) (lf 130855844003982) (lf 130855844003982)) (lf 16577896691)) (node (node (lf 95118293049477) (lf 1144013269854871604) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 9371756733043346669614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 6051207673089068548108) (lf 8389402717) (lf 8389402717)) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 8855401035659521736776) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 936830091722801172) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 13422461000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 138003206012948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132507057873101) (lf 8707908139066776682552) (lf 132507057873101) (lf 132507057873101)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 7379562412976084877352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 1130537662861443182) (lf 16175079633) (lf 16175079633)) (lf 139104664461493)) (node (node (lf 1171595) (lf 1080973869248479267) (lf 1171595) (lf 1171595)) (node (lf 135802102669463) (lf 9371765743541136310324) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 14496661516) (lf 8523620447) (lf 8523620447)) (lf 140204511707326)) (node (node (lf 1581213) (lf 105564659515436) (lf 1581213) (lf 1581213)) (node (lf 12953559197) (lf 1130480481410842632) (lf 12953559197) (lf 12953559197)) (node (lf 7449927719) (lf 14496743446) (lf 7449927719) (lf 7449927719)) (lf 3211591)) (node (node (lf 57728185999397) (lf 17046683732) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1130534358420930582) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167084) (lf 13959299142) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 131954482479139))) (node (node (node (lf 2617368583) (lf 1144006675268616232) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 9298239969427482083368) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 6125057697579801018376) (lf 65426780905495) (lf 65426780905495)) (lf 16577781975)) (node (node (lf 1220629) (lf 131952334995540) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 7527136373262611120182) (lf 35737953542185) (lf 35737953542185)) (node (lf 827427) (lf 107761669537806) (lf 827427) (lf 827427)) (lf 3293453)) (node (node (lf 88255274414891845003001860) (lf 123156980039726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 16845438984) (lf 12953575599) (lf 12953575599)) (node (lf 13282160193960214593576) (lf 972885282657959972) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359067)) (node (node (lf 828755251310133384) (lf 8855193845887406506012) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874766045320) (lf 16845684774) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132507192058031) (lf 129757942218856) (lf 132507192058031) (lf 132507192058031)) (lf 12885426211))) (node (node (node (lf 109960357789828) (lf 1144009973803499566) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 9298023798844391161900) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 107761266884616) (lf 761939) (lf 761939)) (lf 135256306679992)) (node (node (lf 14429642899) (lf 1144052852273938499) (lf 14429642899) (lf 14429642899)) (node (lf 499763) (lf 8855355995265201438784) (lf 499763) (lf 499763)) (node (lf 1990819) (lf 6789149498030877360148) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 88859811120682653817520134) (lf 112162400469046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 738668412469018638) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 8560118003799113007142) (lf 15906726091) (lf 15906726091)) (lf 3228009)) (node (node (lf 3020201997) (lf 7527091322972686172188) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 1130538759554515012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584211025) (lf 14362894422))))) (node (node (node (node (node (lf 286727) (lf 16107044931) (lf 286727) (lf 286727)) (node (lf 95119232770189) (lf 9298023790048298139676) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 14496088091) (lf 130306155323533) (lf 130306155323533)) (lf 132507192107241)) (node (node (lf 1006739467) (lf 900818892459933748) (lf 1006739467) (lf 1006739467)) (node (lf 134702859493557) (lf 7896125292435443646508) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608356753915930) (lf 114358336749576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056315)) (node (node (lf 1543675913) (lf 98966515908636) (lf 1543675913) (lf 1543675913)) (node (lf 1007679) (lf 1135012667535818816) (lf 1007679) (lf 1007679)) (node (lf 7852597349) (lf 91269397528596) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 100616656707719) (lf 138550679928886) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 1130531059349127182) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1044953871946678310) (lf 1941613) (lf 1941613)) (lf 3162479))) (node (node (node (lf 1597587) (lf 819744752848519196) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 8855211866882985787432) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418185) (lf 138005085618292) (lf 62127843418185) (lf 62127843418185)) (lf 9224480056519836713138)) (node (node (lf 918820095354028164) (lf 963870386754863158) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 9371765740242601426990) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 738667309400621068) (lf 8389369933) (lf 8389369933)) (lf 1139548161054572732)) (node (node (lf 85837127663780156267462668) (lf 109962437656616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1080976068271833164) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 9002947938064399990804) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 57727112241189) (lf 139651399532616) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 9932333076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104396091621) (lf 13153910852) (lf 139104396091621) (lf 139104396091621)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 819747502097350696) (lf 13221568645) (lf 13221568645)) (node (lf 7583686697) (lf 8265042157312772997160) (lf 7583686697) (lf 7583686697)) (node (lf 1728595) (lf 16846340214) (lf 1728595) (lf 1728595)) (lf 69826975162455)) (node (node (lf 1433743) (lf 112155823800387) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925158) (lf 8855301945472603127860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818524) (lf 6051207674188580175886) (lf 193520556818524) (lf 193520556818524)) (lf 3293443)) (node (node (lf 303139) (lf 123156845821996) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 1130504670667014152) (lf 12684992669) (lf 12684992669)) (node (lf 15638257831) (lf 972868789983297572) (lf 15638257831) (lf 15638257831)) (lf 3457357)) (node (node (lf 57728185999369) (lf 131956428636256) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 16845668388) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 15838576710) (lf 1957999) (lf 1957999)) (lf 13087604776))) (node (node (node (lf 9597689991) (lf 900827139401121836) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 8264952087519248678956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 6789149491433807593480) (lf 119311441748119) (lf 119311441748119)) (lf 16577896681)) (node (node (lf 99516339626131) (lf 139646433132611) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974313) (lf 9298077847537477845046) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892581) (lf 6124994653782087483412) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 99517413499013) (lf 105565196386356) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 1130511268005314572) (lf 17114325175) (lf 17114325175)) (node (lf 128108608430249) (lf 1044925280483328036) (lf 128108608430249) (lf 128108608430249)) (lf 3440993)) (node (node (lf 1044936279962452104) (lf 6715398554930970476572) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 1130531062167699512) (lf 15772262603) (lf 15772262603)) (lf 16040943791) (lf 13423108168)))) (node (node (node (node (lf 1138821) (lf 16913031292) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 918820091528314908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 138005084799046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1085498367919587536)) (node (node (lf 1155085) (lf 963869287243235380) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 1080958476085788716) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 6051171644292049518604) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 1261038683465875464) (lf 112160655638556) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1548467) (lf 9372026958916594040896) (lf 1548467) (lf 1548467)) (node (lf 7315693637) (lf 9002839851673342902292) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 127005875364007) (lf 12885590080) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128261) (lf 1130538755930636302) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930605) (lf 130853024677926) (lf 68727060930605) (lf 68727060930605)) (lf 3178869))) (node (node (node (lf 1409359877) (lf 878307490923020316) (lf 1409359877) (lf 1409359877)) (node (lf 131404458746023) (lf 7527082322370501181480) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271053890756680) (lf 1130534363923857512) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 13724904574675183108148)) (node (node (lf 918828892453707908) (lf 1144014369366499382) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104703966975552176150) (lf 918829987132964910) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 90169349013516) (lf 16980386013) (lf 16980386013)) (lf 69826975227999)) (node (node (lf 14832607389) (lf 123156577386536) (lf 14832607389) (lf 14832607389)) (node (lf 4094074909) (lf 9298122895628379537484) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 7231862349700968775702) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 31338833174537) (lf 131955086458956) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091565) (lf 1044953873959944260) (lf 139104396091565) (lf 139104396091565)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 918841537642201128) (lf 11074183301) (lf 11074183301)) (node (lf 7583834157) (lf 918826688598081576) (lf 7583834157) (lf 7583834157)) (node (lf 16309182611) (lf 6789068426640514777096) (lf 16309182611) (lf 16309182611)) (lf 13798700558169410289718)) (node (node (lf 82814444134824463330082835) (lf 1080976073842098252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 7896125296833490157620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305049) (lf 738668408912248846) (lf 15101305049) (lf 15101305049)) (lf 3547567)) (node (node (lf 1351843) (lf 98967723868206) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1130517864806744072) (lf 4362592311) (lf 4362592311)) (node (lf 1108016365787996326) (lf 828752496087728164) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3244369)) (node (node (lf 101716168335497) (lf 139654083887216) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013001) (lf 1130517866820010022) (lf 119311039013001) (lf 119311039013001)) (node (lf 110621361578709332567834670) (lf 127557308317776) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 13087653934))) (node (node (node (lf 11208351879) (lf 94563637682220) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 819749695819005996) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254427492502) (lf 91268592222216) (lf 135254427492502) (lf 135254427492502)) (lf 16577798329)) (node (node (lf 98966516703378) (lf 1144031964036055126) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416639145) (lf 9298239977124063477814) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 6789140490831622602772) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1130531059214909452) (lf 1581121) (lf 1581121)) (node (lf 16175145161) (lf 1071975469576732708) (lf 16175145161) (lf 16175145161)) (lf 3162467)) (node (node (lf 11611234443) (lf 7379508363183486566428) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 16845832248) (lf 1679437) (lf 1679437)) (lf 9372026984762366017710) (lf 13691805772)))) (node (node (node (node (lf 1138823) (lf 756690501989851164) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 9371864809538799108124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 1130531063778312272) (lf 16040730767) (lf 16040730767)) (lf 132507124957392)) (node (node (lf 95118293049483) (lf 1135006070465912884) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 7527082325669036064814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 972858892767887372) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 153935386148872) (lf 131951865233436) (lf 153935386148872) (lf 153935386148872)) (node (lf 1564843) (lf 963880277192114248) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 8560172037099036901396) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 8486322024707362447522) (lf 138551351017536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 1130511268542185492) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792233005) (lf 9002947957855609290808) (lf 68726792233005) (lf 68726792233005)) (lf 3162487))) (node (node (node (lf 2483134469) (lf 107212853379100) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 9371756729744811786280) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948557) (lf 1130534364192292972) (lf 16174948557) (lf 16174948557)) (lf 16980549861)) (node (node (lf 1215997189164187654) (lf 1135012670153392192) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 105015777091751) (lf 7379517383576880857140) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353181) (lf 9395814412) (lf 16980353181) (lf 16980353181)) (lf 115457101795695841518534718)) (node (node (lf 1564823) (lf 95669054717996) (lf 1564823) (lf 1564823)) (node (lf 8389107741) (lf 1135039055815114836) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 9076545764274534137878) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 2751766537) (lf 15033172052) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 138003206029334) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 129755526299716) (lf 130307497500845) (lf 130307497500845)) (lf 3506559))) (node (node (node (lf 1105927) (lf 1080956277062172707) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 1080956277062533160) (lf 3691421747) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 8559955857719852957704) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17114783975)) (node (node (lf 12013723795) (lf 117658683621460) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 1080962874132299828) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 9076536752677232869390) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 29140078370853) (lf 112161863598126) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 1130534357481406472) (lf 8523341879) (lf 8523341879)) (node (lf 108807456308923179341512744) (lf 9076626836764408348708) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359063)) (node (node (lf 128105521160357) (lf 7379454319987958022172) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882211803272) (lf 1130534359494672422) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192090799) (lf 15973679214) (lf 132507192090799) (lf 132507192090799)) (lf 12215148598))) (node (node (node (lf 9740205152082650513412) (lf 1144021519279570988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93089501971846011145191444) (lf 7527136367765052981292) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272265) (lf 8707691939896383438856) (lf 15101272265) (lf 15101272265)) (lf 16443449529)) (node (node (lf 1237015) (lf 1144046257687216240) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 9298059838636526469184) (lf 12953526441) (lf 12953526441)) (node (lf 1990891) (lf 8707601874500905631764) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 30239724216359) (lf 139650057355316) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 1130538755796418572) (lf 106115624304824) (lf 106115624304824)) (node (lf 8855486620552901755048) (lf 9076843009546522525732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309923)) (node (node (lf 8633859947400709554314) (lf 9297969746852769595420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 138003206406212) (lf 44535388872717) (lf 44535388872717)) (lf 7584211053) (lf 14362001443)))) (node (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 1144000075715477532) (lf 4228243495) (lf 4228243495)) (node (lf 15973613710) (lf 1130538760359821392) (lf 15973613710) (lf 15973613710)) (lf 16443662547)) (node (node (lf 112710479093893) (lf 864791194952532022) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 82472767504396) (lf 6510321693) (lf 6510321693)) (lf 139104664527069)) (node (node (lf 10478020865789331144716) (lf 95668786282536) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 8855446071655795523656) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1044916484390305812) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 1384489) (lf 117661166649416) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1130531059751780372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873069) (lf 127555697705016) (lf 132507057873069) (lf 132507057873069)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 3154485289) (lf 8855301938875533361192) (lf 3154485289) (lf 3154485289)) (node (lf 132505178579145) (lf 1130538762373087342) (lf 132505178579145) (lf 132505178579145)) (lf 1135041812513980596)) (node (node (lf 11745222795) (lf 1080973874818842696) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 7379562419573154644020) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 129751768203276) (lf 8523604055) (lf 8523604055)) (lf 1148555360443678910)) (node (node (lf 1843357) (lf 109962706092076) (lf 1843357) (lf 1843357)) (node (lf 16980123837) (lf 1130481580922486792) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 127553416003606) (lf 7986798663) (lf 7986798663)) (lf 3227975)) (node (node (lf 57727112224777) (lf 123159664394326) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1130537656955863062) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855504637150434525356) (lf 127557845188678) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 10940022812))) (node (node (node (lf 4764852231) (lf 810742501865848876) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 9372026945722454507560) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 6789140484234552836104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577781943)) (node (node (lf 3557007381) (lf 131948912214083) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 864791189650931766) (lf 4362543157) (lf 4362543157)) (node (lf 876647) (lf 9530032142) (lf 876647) (lf 876647)) (lf 3162383)) (node (node (lf 88255274414894044026257412) (lf 131953073193006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 1130481581190922252) (lf 1581247) (lf 1581247)) (node (lf 16175145191) (lf 8560172045895129923620) (lf 16175145191) (lf 16175145191)) (lf 3391835)) (node (node (lf 1044936279962468516) (lf 9371702679952213475356) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 1130511270958104632) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 135255500439656) (lf 17114734831) (lf 17114734831)) (lf 12886237248))) (node (node (node (lf 900812293645844612) (lf 1144021519413788718) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 9371810775139363586092) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 936823494653034504) (lf 1007709) (lf 1007709)) (lf 135256306548920)) (node (node (lf 12282159239) (lf 1144052856904466556) (lf 12282159239) (lf 12282159239)) (node (lf 499739) (lf 9298077853035035983936) (lf 499739) (lf 499739)) (node (lf 1597603) (lf 7231871355800711905300) (lf 1597603) (lf 1597603)) (lf 3309861)) (node (node (lf 88859811120685952352403462) (lf 12214501430) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 1130494775464869902) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059)) (lf 3309929)) (node (node (lf 7315234853) (lf 9371765730346996776988) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 13153894427) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695761) (lf 15033720928))))) (node (node (node (node (node (lf 548871) (lf 16107724912) (lf 548871) (lf 548871)) (node (lf 130303739125925) (lf 9371810766343270563868) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 16846094406) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107217)) (node (node (lf 9597722763) (lf 918833285130780707) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 8855355984270085161004) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 1044953869933412360) (lf 1810643) (lf 1810643)) (lf 1024123)) (node (node (lf 3825393685) (lf 100066027552796) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 1144019866924777536) (lf 417835) (lf 417835)) (node (lf 7047258181) (lf 7231952420594004721684) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1130533258372415502) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 14496874534) (lf 68727060930667) (lf 68727060930667)) (lf 3244399))) (node (node (node (lf 7158066364012550996100) (lf 819740898585133084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 6715398561528040243240) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 138005219836022) (lf 62128917192781) (lf 62128917192781)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 1135007172595253302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 7379562416274619760686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241755165) (lf 972867688861040652) (lf 6241755165) (lf 6241755165)) (lf 1139548160517701820)) (node (node (lf 10537312397) (lf 112161460944936) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 1135019264605585484) (lf 4362575901) (lf 4362575901)) (node (lf 16443547813) (lf 114359142055956) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 3825541159) (lf 13690896460) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 9933119508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823949) (lf 972891881875308612) (lf 132507057823949) (lf 132507057823949)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 900827139132686376) (lf 10000375941) (lf 10000375941)) (node (lf 7583834159) (lf 8855337967672552390696) (lf 7583834159) (lf 7583834159)) (node (lf 5839167571) (lf 5460866824533992112136) (lf 5839167571) (lf 5839167571)) (lf 69826975162423)) (node (node (lf 1204243) (lf 112163272949836) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 900818887158333492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348688) (lf 6125057700878335901710) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 319523) (lf 131952938975276) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 1130511267736879112) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 8560036937906308562980) (lf 16577847527) (lf 16577847527)) (lf 3490125)) (node (node (lf 101716168335525) (lf 138553498501216) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 1130504672680280102) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574767) (lf 1044953874765250640) (lf 69826572574767) (lf 69826572574767)) (lf 11544059948))) (node (node (node (lf 10134560903) (lf 918828887084204067) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 9371756731943835041836) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 7674593206973476683784) (lf 135804250415255) (lf 135804250415255)) (lf 16577896665)) (node (node (lf 99516339626117) (lf 1008923977362178134) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 9371864823832450269238) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 7231799298206673846292) (lf 1925349) (lf 1925349)) (lf 3408153)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 137998105100300) (lf 1564847) (lf 1564847)) (node (lf 16175145189) (lf 11006427172) (lf 16175145189) (lf 16175145189)) (lf 3490145)) (node (node (lf 1400875) (lf 7527055294175667142684) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1130533261190987832) (lf 13758980235) (lf 13758980235)) (lf 17114718439) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 7896125283639350624284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 138005219033158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507124990184)) (node (node (lf 42334217805837) (lf 1008905283517022260) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 1144008871808499756) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 153933104447496) (lf 10469670940) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548459) (lf 9372081002112122585152) (lf 1548459) (lf 1548459)) (node (lf 7315693605) (lf 882786895523250196) (lf 7315693605) (lf 7315693605)) (lf 3391797)) (node (node (lf 127005338427527) (lf 117660629778496) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 16845488142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722466349) (lf 972885284000137272) (lf 62129722466349) (lf 62129722466349)) (lf 3228021))) (node (node (node (lf 2483101701) (lf 900827138327379996) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 810740297540993064) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755400) (lf 1130537662458789992) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16980549875)) (node (node (lf 1171471) (lf 105564055699520) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 7896125293534955274286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 91268860657676) (lf 15101304989) (lf 15101304989)) (lf 14093884496544902529118)) (node (node (lf 103914386137229) (lf 131952670539816) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 9371909871923351961676) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 738672806958759958) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 57728185999399) (lf 138552156323916) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1130511268676403222) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 14497120324) (lf 132507057627309) (lf 132507057627309)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 92369916166184) (lf 13221666949) (lf 13221666949)) (node (lf 7583834153) (lf 8855355982071061905448) (lf 7583834153) (lf 7583834153)) (node (lf 1089988771729391762) (lf 7231790284410349322248) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17114783987)) (node (node (lf 10134659219) (lf 1135019269370642508) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8855355988668131672116) (lf 1515577) (lf 1515577)) (node (lf 15101305041) (lf 972867688995258382) (lf 15101305041) (lf 15101305041)) (lf 3383707)) (node (node (lf 1368227) (lf 100067235512366) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 138003205914632) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 972878685588095012) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 128105521160359) (lf 139654889193596) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 138003206160422) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503521126143666995246) (lf 129756331606096) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 1080971124496269356) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 7896026213243641315372) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254360342678) (lf 7674674271766769500168) (lf 135254360342678) (lf 135254360342678)) (lf 16577667257)) (node (node (lf 98966046916740) (lf 1135030262339436640) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288703145) (lf 7527172407557188288576) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925351) (lf 7231862348601457147924) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 8412526037914533249156) (lf 123157382692916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 1130533258238197772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175145129) (lf 1098997067341004836) (lf 16175145129) (lf 16175145129)) (lf 3195235)) (node (node (lf 15772000427) (lf 7527082315773431414812) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 107756837699611) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 1335380)))) (node (node (node (node (lf 1204359) (lf 756694358065217564) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 963856087936303132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15973613770) (lf 1130533262801600592) (lf 15973613770) (lf 15973613770)) (lf 132506990739664)) (node (node (lf 112710479093899) (lf 1135014320561684532) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 810743596075876398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 8559955859918876213260) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 237595) (lf 138548935098396) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 1080973869248577608) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 9076680871163843870740) (lf 15906709733) (lf 15906709733)) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 139650862661696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 137998641971220) (lf 112713432342661) (lf 112713432342661)) (node (lf 110016382146554406048989228) (lf 114361557975096) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211639))) (node (node (node (lf 4630618117) (lf 1008892084880957468) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 7379517376979811090472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206729) (lf 1130537662727225452) (lf 15101206729) (lf 15101206729)) (lf 16980549813)) (node (node (lf 148437156880390) (lf 1135014321366990912) (lf 148437156880390) (lf 148437156880390)) (node (lf 101717107859607) (lf 7527091336166825705524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232406172) (lf 8707800028486463782924) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 140204511772910)) (node (node (lf 1564815) (lf 98967589650476) (lf 1564815) (lf 1564815)) (node (lf 12953559221) (lf 1144052852273938516) (lf 12953559221) (lf 12953559221)) (node (lf 7986864231) (lf 10066903062) (lf 7986864231) (lf 7986864231)) (lf 3293509)) (node (node (lf 7046766629) (lf 16107044948) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 1130531059885998102) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127393965) (lf 118761215098950) (lf 139104127393965) (lf 139104127393965)) (lf 3539327))) (node (node (node (lf 2617319431) (lf 1080971124227833896) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 1134999473396285480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 9076464691784659927048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114783959)) (node (node (lf 14161207443) (lf 123156241842260) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 1135006070466052148) (lf 4362543159) (lf 4362543159)) (node (lf 876645) (lf 90169483231246) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 88255274414894044227608610) (lf 11677630510) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 1130537656016338952) (lf 8523341871) (lf 8523341871)) (node (lf 13282128667113555558440) (lf 101166076067876) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135)) (node (node (lf 128104447385737) (lf 7527028272577902870556) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249731208) (lf 1130537658029604902) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203907735783) (lf 16376332404) (lf 140203907735783) (lf 140203907735783)) (lf 12214362166))) (node (node (node (lf 110512261111943) (lf 878307492130979886) (lf 110512261111943) (lf 110512261111943)) (node (lf 93091568025198314593337380) (lf 864785692092792876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687688) (lf 101164197019656) (lf 123159866687688) (lf 123159866687688)) (lf 15638143161)) (node (node (lf 5838921751) (lf 1144046259834699888) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495992488) (lf 918839882737614912) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1925315) (lf 9002749779680795328532) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 88858040197222780681601030) (lf 105565330604086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 16845471756) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 127554355527716) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1130531062973005892) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913489) (lf 14362632278)))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 1335435) (lf 1335435)) (node (lf 3154436111) (lf 9372080982320913285148) (lf 3154436111) (lf 3154436111)) (node (lf 15973564558) (lf 16846028880) (lf 15973564558) (lf 15973564558)) (lf 16443662515)) (node (node (lf 112711552835717) (lf 864791188510081078) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 7527091332868290822190) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 6125057699778824273932) (lf 6241820749) (lf 6241820749)) (lf 139104664527037)) (node (node (lf 10478164980977407000588) (lf 98967321215016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004373065187498) (lf 9298239987019668127816) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16443613413) (lf 9932685332) (lf 16443613413) (lf 16443613413)) (lf 3440955)) (node (node (lf 2751782949) (lf 123158724870216) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 1130533258775068692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127639757) (lf 129754720993336) (lf 139104127639757) (lf 139104127639757)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 1144021518205829148) (lf 9463472261) (lf 9463472261)) (node (lf 4362461229) (lf 7527172394363048755240) (lf 4362461229) (lf 4362461229)) (node (lf 132506252353741) (lf 16846274670) (lf 132506252353741) (lf 132506252353741)) (lf 2023543)) (node (node (lf 11745222791) (lf 1135017070347386952) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 7527136372163099492404) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 134149814779916) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 1843393) (lf 112161729380396) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 1130484879457419272) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 6789149506826970382372) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 3825541129) (lf 131955757547606) (lf 3825541129) (lf 3825541129)) (node (lf 119311039013061) (lf 1130538756467507222) (lf 119311039013061) (lf 119311039013061)) (node (lf 9298240007368015970476) (lf 1769542) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 10469531676))) (node (node (node (lf 2617434119) (lf 878300894926897196) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 972867688592605192) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577650871)) (node (node (lf 5704491029) (lf 138549404860500) (lf 5704491029) (lf 5704491029)) (node (lf 3825639465) (lf 918834385179476022) (lf 3825639465) (lf 3825639465)) (node (lf 843843) (lf 114358739402766) (lf 843843) (lf 843843)) (lf 3211535)) (node (node (lf 99517413531813) (lf 138550143057966) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 1130484879725854732) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404873) (lf 8781532974780047196196) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7181279307) (lf 138001057890360) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735727) (lf 135255768875116) (lf 140203907735727) (lf 140203907735727)) (lf 12885450816))) (node (node (node (lf 900812293645844612) (lf 819754099167117364) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 900814489111822380) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 118756383178760) (lf 778323) (lf 778323)) (lf 1108019664322756792)) (node (node (lf 14429642887) (lf 92369446043676) (lf 14429642887) (lf 14429642887)) (node (lf 1007677) (lf 9371864829330008408128) (lf 1007677) (lf 1007677)) (node (lf 8929278100447367282850) (lf 7674593213570546450452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 100617059377319) (lf 117659958689846) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 1130504671069667342) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 107763280150566) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 7315234829) (lf 7379562406379015110684) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 13154345028) (lf 114912724082885) (lf 114912724082885)) (lf 7584194665) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p24865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51c1bd86ff0e7205ec77183a69e531164081419983320ac6158831e9e4f0f8c2074f2580ca01ea749c147044217e47494de18af23782762c5331d893c8e0d78ea11d233a442ab4e3d829e0b0471e4f219d9a1552141c48d08dd04a61f1841681e70a0c09480f28573053c15c4e7d8ec61d3e3d2874e873f0e041cf40d79cfa124c06b844e81a7034c249439186f20e4278fc14702f53bce0a385351de53b1e2998ec6833701bc0a782c103353c7629983a49e3702f40134ec9828e3b2278cc5331d9d0ae62a582b88eff387475b46d78dae1dfc2aa4f178efe1b5a78ac5eb0d7939ae2ff8554873f013c1cf479f897639aa3c0c79f0f013c4e1f184929e231444228862c8f3b011403f46dd8f3a1b723c3c7990f0d3c3e020807e8e371ebc38d83089e1b0cfc14c4f0b89aa0e92784c451145d3c1e14f8ede9e0b010403d4edb80c63b6c7504f038cbe11b2780c1d901013bfe1c0839e9dfb010403c4efb891a11a277cceb306c20c641184ef7807e01e277ac03f00f53bce14f817a88370f8c20d4ea1828e3a82778c5770b2d3bbe1bd82a51d7e3b7c382c7050e7d3b6e76d87069ddb14e41d24eeb824e011c0524ec59d8a1c1a3cac64f09fd1dbe3cf876f09c51cde0a781988d8f1b1c39b478d8c9a1e343ce87949dbb146c76e4ee9803a02aa773c14700ae3a8629f8ea085730ae40cc4ee586f200c41c84ee388b20a740814edd87023b72770c5410da11cce0f9831e8da71b4c39940f1825e03c276ec04f1db93b7e0a3854102f5073e2a281ce9dbb0f141cf4edb8e461d0474e4ed9824e011c0564de98016006c6f44ed78016005c0754ed59c5e1cea765c00b002e3b2a382c75f0e093ac675887309da7140c2ab446588ca124a768c5571d9f0e94766ce850eed3b2e09380ea9d9308840bc4ec78dae3b16391874107493b0e2928e889d830e046f4429b854a0a6a75fc53d08b60e9a36ac75f0da90b2e033807e85930b2418982ca9d5b00fc7564e7b828a39ea14dc14705353af60a382a1035e05ec7488558816302c475dc7030dc31e64370429b8a6a017c0bd429785360c3414b4eb98bba1ada719c3691c65170e0a6804902d116fe1f1841889cf170c27385be8e131e2c3844eb78a66155a75ac52902e13ace1b082c28eff1c8c3bf4eb18f3a1ce41d24159828a00d410081589d5f033c0774ead810e029a755c14f0337152c0cd4ea986b638d2390c3090e5e1c823d9c2ab0f661c663cd87189d4f0e0429483a09d4b021c0524ea382a207b401346d180b21b42750c2a102f53a7e00c84fe9d3b15041d2c37b07493a6e1bd8063074d1e463c487909d33096418f4e97829e152427f4e95839a152403481968df301d437c86d38f3e1b4a749c55502f23a463b687768da30dec1d280750e721e743684e8f877a0ec45a54e8d83d608c2745c4530f4e1d463cd87509d130e041e387a3808a0e7a0aec1451c4a0572364c7a30d923a1e3b184c4871f0de41c743a386f60e8a742c79d0e713a0e0a281589d03019c03d46958d0e1a5273ec68f1cf939fe1bc8507076e0e3a73ec61d092539ee13685090072056a056c0cf01d502a61b586ba801b02a400680ac9cf315b421e86169cef0d7c346864f0d7139d619985950d3139ce3b387690e5539c624b84c09cdf1a341af86ba8d4f12c43534e6d87d21a442f186bb062a160a30dc68b0d4a1a9c30d851f09fd03b6076800f01e5020e0a680430a4e0a240e9816e8103020c00580808d87013c1cd46c180121b0c3604e6b898e1acc734c7ad0ec11ba63cd86e88d7b0da435e4e678a360e620e7c14f056e073c0cc4e478bf214bc2ac4007800e00047234e6584c20c7a731c2590589398602780ee9cbf1e743bb4e5d819e040a35ec68d0d79395e1c08e569cb70e040a68051004d396627884e51caf0e84218839e8f2707ac10647858f3a1e12363c6c70f2539565c484929ca739343bc4e518a5201441ce4e4f8ebe1cda726c79f0df1392e068831e9c93033c026828f01dd391e28385571c3a0e42722c4ab07c610cc205427f84fe149c30f863c9c87171411b4e418a4616f271fc68d033615242a586bc9c7b152c0cc4e3b829e066a71cc0c5046d38de0628e3583d608da3c1c3e30f05389e71384c69c671a342f586ba8f0710c420546d98f321b62389c7990f051b3636687129c631a2c3534e2f8f3e1cca716c7830f321cd2715c7610eab1ebc3aa4e298dda1d8a713cde50ec51d5e3b487569c4b1cdc3af86fc9c4712c42084e218672382a70fc7110f361bba70ec7330f3e1de270dc24712a52a9e1a88357154d38662bc85ba9c2f1c443cd87a69c2b07ac1194e138d961ea2708c08d0b0a382a6fcc3311bf1383e1668319047538360a88153063d382e0f582129be337c44d04e09861e08ca703c68b068e16dc3544deb8d0e37aa6f6c34d1bd938166f7836e9c071c9c376c7a50dd938060af833f041937fe393870f8f4a1c3a6fec383070a124a6fdc44708c137e6254858d0d3137de12c8df583d60cfc18f4df3822e12a40904df1849a24f26f7cde50e4d1b3e367875508c137b612a82aa9bd712a434b4de98a4a0e7a6f3c6f70edb1e7437f472d8d9a1cb235fc6bf0eda138a6f2c7a50f451eb63d787ac8de70cfc10746cb8d961bca6f1c117093a0c9c09044cb87ca1022264c4cb08f213226f0c3e9082d) (q (ReplayFast.packedGroup 6 0x1e40ce8d2a9947152c0cb41f383e613fa05bc2b70326086405b45cf8446173a360c5330a0e3b422adc4ef0b71032670e85508167335c6a48029075202cc748873d0dc2017410f80b68167350c6b4802901660f446b140b3875202cc2ad8d64806738bc02e837b19de328c064808500661b02662c3f31cfd33061f18408806734c40198cee962b019c03c4741895a1a8239cc11b02850ace15981028bef017c39c455b9dc6180c3b6855a885f0e942fb8f2085831ddc048ce851d2100a66b480910582331c0348b15198a3334030842f00fe00a4022803f0082332c6468cc107ea34b46688741020e19c46648cd30e4614442288cd507263b543af4d2d80c234b2217c069033a074466886030ab21de43bd8e2f0e3e333c77a8c8d1a62332c0228477073612fc1f6842e962b331c7588d2e8e83356c3a087230ce633cc6b88d6f08b6114458a47418e82353a36fc6df016934be6b480910582331c75d8d2e9a9b14142ab4d31806e3af2697c0691a5e01fc022803f193534be697805d033a34c2695c6030ab1331e6a68d2b199a331c0488cc5058202040ce81d91db9353669582c10122353404043918a220e426a6c19d1a9a3a9c6a44d4d83b23532695cd2b01220b0475d8cc49dbb383c6644d2b8582024475d8d2a9d7f267407b89789d77267407b89791abb0d8c09c47af843e05e23a0c10719e50b0604080910f5e33146b487411d7e0b0476e8cc103b2041c66447af8f5e3574758c1d1010135766b48d5d008a16fc1cd47af8f5e020273ac0450a360e72652c5e108391ebe6a4819d1bf2359a3a0cd690e82329466747418f5e0114034807f03a21d02652cd69194a3c043a04ca5994a358c6a28df98a823aea6a6cd4d1a5e350c14f821f12f23be44a94d319a6214cc30183a51d9a1562695cd2b00b634bc69881ab1bf1383e14f87049bef096c06c4d6180d201f26accdf71aa206ac69f4d4187c6102a696c0371d7a14cc7584c9b993634c46978d2d0a66017401b8eb11d79156e3bb85598ab613542ac4cf18eee1542652cd4f034e35121f3c3e70115327e1b08e0e8123024404046df8dbe1b84717873d018f3c2c1c7409181220744740819d00ce003c081829d194a010401f80451ad2031c3828c9f0b7e2662652ce81008a35a46b383ab1ac10b0666683ab199502460488080816735940d58d4281233a0401f8045005235a40ce8d5d012233446668c8d199614cc75e8e2f0ef23292048cd6900ce3a04022803f001e040c6ae8041012216fc0ce829d1aba1c1402e8999193e0b0473a8533074a1cf474286e10eee02cc0428ca3194b180c76f4c9f993e0fd46a04091805235946528d5919e202141fa8ebd0e6a1b6404880df13353bbe70e8ede9abb35746b283b71ab13bb676f850700761de471783909dc7016c10f853502f13b7e28385549d7f33441d88ccc9d77016c10f81791d7602da382ce910e0a3ad275ec3f51cfd35761d883ab1ab93a9e02e8df88e0f1c1c7484e7599a235d4654805d0a7a02141d2873d0dc202ca735c5210739397e2b5866b0ce2189427f4177891a1062063cccd1a8633c46528147043e016c0198085016a1b7c370870302ee05e414e84df0206031c3604e3f8a363bfa6fcce910a82087c38347419ac60ec46b547078e821c1c0bc4df78382069c6a34ded8a92065a3d7cd630756356a3d2c48908311e7624e84c481af37f406b479b8a6a3af23ccc0471cbd1e2e29a8df68f13140c73547758a6a3c8a3b9c3c50f391dc60288ea68ed3053c71f44038702100a3b3c0631ddd1d7e1bd8ebe8ebb018c783469b8d0e39d2090c1170241055e343869a828b05140ab415b828a056a091c1170245049608b8124823b045c08e411f822e047a1c9c37907251d6e1688dec82fb051c0be4177828e05da1d3c37b074d05e60a381788d6b1a2435a46b18d121ac2357c6890d5d1cbe3438df88d2f1a1c34b46998d0e1a62359c6890d65033639780cc8deb1cbc37a474d8ed21d9a3a3c7690e8d00263af80088e7f1d7c39f46db8ebe1b6a3a2c78b0e891c463cd87108dc71e9437146c58f4a1b123a1c7a50e8512163d784848e2b1ebc38a42578f12095a38fc7990e99138e3ba84e28e3b1dcc271470d8ee2138a242c75b09091b8e3ae848486131c7c18446c58e3a0c2212bc70d04ad033637180cc80131b1400444f589ea16ea75cc05d1dd93ad60318ede9d2b053475a450f829e3a520acc50f02b13a763468eb89d23018c74e46a78d161a9a73dc1bb1cf51b0e1c086c29ccf0e0473346258d1e18920fac15103e91ade34686b68d731a3435c46bb8d1a1aea0cbc14f032d06560a7819482e305340b8416f829a05ba0b5c14d02d505b60a6816c8327053c0c9439b87020e6a1d0c3810741160e34885828d4b1a2c35246a38d161a8a350c68b0d4109960a98264889f0e142274169829a05a2354c68b0d5137ae19a8dea873b0e041ce439987020e6271ec06f1c79073e03781ce81531a340544e5187023942703c4b11c0d100e201839c8f470c6418a82c4842f0e043d1417b8a6a051c748817a8423084418782169d2717c42a84e5f824e03a400e80a29bef06ac74946ff839a0202116c5330dfe397c75b422986c237da0ccc1cd00d2053c74a8549045208b40cc472380d2073415c47078e461c1a735c1c11cd51ce60d78ef28dff) (ReplayFast.packedGroup 6 0x3f6621d86129faf0f8c219840e9fab048c37a87ab0d313f4e21d84d29fa3013c7984ee98b6e1a9a3cac5e309fd175e32a87948b9b0dac05486b90bae1e52157c24713410ab61b58138841701241058170825f0abc18082ac81e315dc2e64047808e04bc77480f09f9f013c1d04e938a063a4a72ec0671cb93f36139815a9f97018c2174fc9886216fa7e3c29f02f53f1620085b89f8714547e1470780c61c1a7e1c03d1f853a0e01e85151d053a7e00d8e9e9f870e3c7128e828e0f15043834fc18b72027c2dd4fbf81c2037c4824cc98a42012c6644ecf9d9e3532770c02b1dc1389e71386989f7b10047284fbb80923eea788c5c5083d198633082cc8d8f1b1c7884fbb8a46082c0b64fb980ca10627dbc03f00f91be628a803d0df23a0a057c0af08313ed628181b10aa934c62a88e1d1a613ece25483350d313ec61788374998f0ecc6634faf87e212127c6c2f506e90f0e290804507863e327d6c90101ba24da7d5c0b708313ea64cc890b011e24f2770c1a91dc13e9e2e284169f4b17ec2154fa38c5e1a927cfcf9f1f4224ec12089929f4308fc12389469f3f24d44ae824d12a114e629c86d09f3b1f9c27f4f918a423e427cdc08f126934be02c8d2e9f3308fc49e478b80c61e2a7cbc059074d3e561c083d89f2714c42ab4f9188020e627c7c521077e3e36200839c9f170a8443f415d82ba0e3a049c08501251b5e02c85ff0a06070c1da85330dad1b4e36980749f133c5c03a4f878a8a065a7c2c5330da1169e04781228b37166c2d384fe9f07126c70286989f030d2425a8f671c6218bc7bc4ca58872031465247198e321ca22bfc6910afe124a7bfc49d1db93df607d80ff004d1b8e25d8689022e12743714f7b87020e0c2044f798b4a166427f4b09897212ec5844f778b5610427bac52519aa3bfc7b9c09d02613dc6141841e883710d420d4f6f87c610427b6c3b9076e322a7b5cdab18f60ef46d94f6982fe08d27b3c3490d493d9622384569e9312d47a44f638a4e05c211cc6570d7108d611c831504693a7632b8e9c9e2b195c78a469b8932389c34d4f618b5610227afc17f05913d662ef8f589ebb18fc1624f5b82fe1e8c1194f5986d21aea0cac54b03293d5e03681929e7f3cfc3d34f5587d6022a7a9c52302d93c1e06d8f069ea3129434c4f4f83f209d20b5c52302d53d362a385ec9e97149c29186a89e930d247184f47894a1a6a7a2c62b1c2d3d0e2b781e49e8318dc3524f3f8ea2115a79ec18b1d6516762d4859d09fd3cee1a886b09e730cbc315869688c31d5c2304ef3868e3bca79bc15f05213cd62e386b29e67096414a4f318a423bfa797c18505853cb61a38f2b895a1a923a3c74707f5385e1978e170d2d3bce2568ef29e4715240ca4f218f5a1aca3a9c6f50ea53c2e0af82929e0f189c14a4ef981b60a5a779c5ad1c613bbe046858504253b7606e81209c2f385c13c4ed58632083a768c6490d6109a612a871a840709a410147578eae1ed23a3c7470f513b26293816a9d831bb43734ebd83de16e275dc04d02d13ac60bf82309cff14740b54b7b8a2a2dea729c1b316f537b60678e5a82f315040bc419980da06626bac6030aa935c63048574872311441c84d6f8a520efc20140b780da02da6b6c04902d9359630f826481e3011c0784d6380de0adc39b428f809a149c147816e9abf14941d04d4b80ea350e36a877d0ab134be29983b5005e142436b41f583ea0c7a2c0c58103e934b6067828701dd33be29480511dfd1b5e36b8074885f14bc2174cd789a211da1e0c51b0782100a66ac04f1d81100e02584028a7714ec7644cd1850e05ba666c26f1999333e28a838e999b144c0ad4ccb875e0e92663c53900561b42654c3e50b05329e12c82c69937012c71f4c8d8c060ec42aa4bc3871e38742aa4b7b806a07ec7414b7980be0a7c78f4787875a0184360477f8a4e05ba3bdc03d075a056c7298eb68e7713940b646e18a3a05b236fc0910ded173e16085548a1f14a40b744db847e256226bc3cd010110b6294816c8827010c0b4440d808601e21f7c40d0912104a1d1c54100c60884383422f8a0e1dfc6984199845e03ce2a48e3a816f08bc6f640b39dde34c2019c363058d00a631784fe800f00cc05980291ad2001c66783a907a20f1c66880b71995001e0198ccd16f22dec0598029075235a40ce81d119a2180c2ac87770ef63a1438f8ccf078e332c301853307460e94216842b000e12e424c83ef088e334a05bc0691dee32341fa8d310e6a1c7c301842a806702cc01981d100d23bdc2a28197043200a41e483d1075235a46b3805d1ab6329c04283f5006e1b7a019c0b300d200a41d48d6700ba331c0e687231dee00cc6ba8ca90a7a02141d2873d0dc202d410c850f083900ce6b48d6700ba00a41d48533074a3a143bb873d0f0e1b8439d8cc7016601a40e68ef7016e33541e38c9b0c0615442998069039a3bdc26b84db0a0e173c5e180331abe066402080f299ab35a41d48069039a3bdc301805d0a660e9474287770e7a1e1c370855109ae173c6b6850f043202d40428ca699a713143718762818f10ac3a587491c5e3a140634cc7998e35a401483a91ace0f1c6bb805d0a660e9474287770c0615442ac85070382352a664c4070741331e6b5802907a602cc6b48d6700ba00a41d48533074a3a143bb804500d2))) (q (ReplayFast.packedGroup 6 0x3be63138ef8a20703142f08234a20303f479e45bb8a3e16ea2a5c55d0a9543fe82a86b2a1fb07c47aa50fb82a2053c11950db8522436c0b650f9886a184287bc5230b7543d60c18234a1e7192435a50c7a18e1aca802c2590c7218c480247338d221cca878c5e50bd213fa877c0fd01f2009a876c0c51fe216062c0806f046143ae149804d0159408634790208b0308dc11885490e6d02260448580a1d312d47a4905b0af202a280cd01900f53dce25983411ee5439e77e8ef702614396225849283370d04073819aa1c715cc03d50e18dd2044283ec62701b63d92465c36320f9232646488cb004d437e25e86491da2111c07b84609adb436c6b68290a1bb1e8434c50db8522149c14a50d986c60b1286bc3eb083d3cbe1b18f2ea00f09648034c71810231c286ac2930a461af2086c6e90219120e1c4845309060fea869c1dd03ca01a471d50d18ada1832867c06500f143361ae8374a197196416350c98ada1a0a6f7cdef1bd5431e36587b4a18b15bc30b50ab8dea42aa82cc35f20b1417e21c905e98b7147c28c860c8377319462d81bb18d5410604a9041004d152e2a5867aa187380c1b74ec19d82045285fc4a3217d43062518327217f037c090418f9eaa17a4013818f0475416e3458fe50152151c82d50bd81ea3fc20b2c33f02ca41fa85dc133083d18ee19f863b0b661a8a85cc095011542de0df81c3035235ea85ac3351be542ce2d784350c2540be22486510c6240ba2c1c59d0b0613fa858cc8b036e318a63ec3ad18f931b663681ab191542be12c82c2a15b121c098501980ce4062836c33520d93f5619a84a91fa942ae3d58156a1531da409c50a78912107a852c3e3083d428e248841ea1430c641065071a0e231b284fcbed186607145ad509d81d60a4284dc0db05211e562f387950d7509f613e831ea1331ea43658ff6a12f35f463681b91a91425619f816501ce0a42849c17505b23192848c2590cb20b12847c0670205413e19a904ea11b003c081508b80d21cda755c1e503ba01a475540f380d203ca844c0c51d51421e02082969e5f03f479750858e2a1b92841c6591fc942060f58e389ffb16a47fe4e3986ce38e283fc09b041941f632f8101058d41ce7919072a0f712941fb869899e31afc678507980de3dc283bc0a109663c9a83ac17708d541ce7ab841ca0e3318c0d28c8aa0c7096482582290d1e418a837c34d05ae0dba836cdf31bd640a606d902883330dac0cc506b84b6033c148506986521a5a833c6371ecd38e62f08e38a0cb16b47f0506384b208a41b08691200941862a38662a0bf15b41ed505d8b5e08422e6c0a90ba2173282dcdfd0c35066e0b182908333066c0cc86b6a0b3177435d50578b561a9a82ad00f0f6d106e2f0841aa0a7121c24684108837031420d505182a640b21b4c5eb06d1413e6f286ed067e12a478386550d323bbe18c8eeea09b1a440f7831ea0970cfc0b38639052541262e28610a08f019403e502b814240aa3b4c0c10ed141162b7815f03b9410e25486989beb096c6fa503f89520cd481f81209e3702fc78d4f7381ce3dca820c1dd00d2079281fce131bd540f630c86c6a07701bc0cb4e2d9c5a165a81cc0e501ce009a81bc44f09251da605d80268337066c3b4806d055940d6239846c833306643b4806f027140ce18c830f03e540c618c830f052540be12e86248d8f1b1c1c846bd85260a54026816c86d30da471b46578cae1af22c1c3e90b0540b612d8026a05712cc09850298c4e0a62813c233204e08da0f9ce0d03e60c7a813c06d0e6d409621c85dd204715b430a502184ba0c7a800d0010531407e18f8e0d03de13fa80ec383082d406e00e8102a033019415650178142050a13dc27b063d085613d8214a02b07bc654501388620fba808c34d1c09403e396836ea01b10c4793500b868a02841095009868a0284705500786c60c7a7a8c58b1ea1401627f8fff031a0b12801c2591a5d400618c82149fff194c32e84fe8ba7174c2ec84fe806709640194ffd867e059c7e6c1eb041d17562ea85db09fd3f2e1d58f188f3f1a243cf4e0986b638227dac3b11f953e0e29a8fb48ef70ca47c1442f876210ba28ac5150ef508be1d8822e991b14cc64640b3876e02ca360c3ad0d813dd62928f749e6b0d5c79a4e93897237ea297c52f1d253e4e2828f929eef144c7e64ccb80b2332a785c4b11eed3b761968edc9a5f0cfc78547af837a34ba159c0d50565046602d87ae819b046406642578296095a2d3c3310b4d3b461aa8ed09fc30d0c7f04655866a19527ebc4ab1fad333e01e8cce82f3018c0bc4f3989423ce21c8c03b07213b8e0d58ee28ebf01843af420b8a46082a7e7c5251f9d10b6028842c9ecf12d47b34e75879239d274ac0511d293fee34583490d5216c42cf8493089213fa7fcc499084e131a2d3c4a70b4d3c1e19a84a90dda37940908f071bd53fde25080df066a0482759c17f1d653b4625e8ed09feb194c32e859a9fe712ac21f84d29eeb0e642598f749fe30d9c06281389fdf12ec2624fed89721e725b5cb6b092535760808d5c9fd712ac21984d29c1338241ba4fe9898a3f9e73486b09d630d847584fe586d61ae27f1ce73098d3f8631b86a29fbf17740544fdd86320c340af820e9dab0cfc76a82929fb70cfc179815f1daa3c2a32ac4a90245179e2f386550d6d) (q (ReplayFast.packedGroup 6 0x479c2b58930a3d3047c71484c2a3cf0cf43514215867e0c6410a42a984aa0aa28f2c4bb06520d4426387610ec61dac3d68de50e5a3cec34b836f0c7e189c167867ea39f18dc8e751e3893a125c48751e1867a415a79fcf390c563cfa8dcc32d024145d61ab8c728d6b125c24d8a5685d30ba435a50e9869243a2848c2e72121411617990449c6f0d9c71b50fd864e46e27bbc34722e900e601c8f769eff0cb47bf444d817a43f2131c263089908b6031822c9ff712d47fd40c78756031a72fc5631cbd389e24d8e26a3bf0d0481c90510531476619391d8a3bb0d348cb51cd897647342624aa586a20d3c1a68aa4a3b70ccc34b51b9866246e28ecd0c30245475e7098f46a3ab1bb432a808d067e084c18c8f06a3a73d1c49d51d1802a002c05145838c72160a8d9cfe90735160e0b3852a83df13fc0f78582a36346c463c91b3190d473e1a186a89fcf3f9c26351cd9e421d828e5c4bb1e754726189830b0525471e791819706c603f409c51c580ae1e6a8e1c01f014547060cf81b518cd46d60a691b4a37f12d435451bd86a21e7a8ddc491082d46e619a8a7aa36f0c9c09151b1a36236b41d78dbca36b054410751b3875a31fa8d8c3b5077636828d7c499092e2bda556c499092e2ab28d6c9b1084626928d5c0590d8146361a0903920a246328d4c4231279469e24c8497134d469672883990d86149414b51a38a32147414951a1a326262a8cfc49b092e2c1285bc94b12c208fc4cb5001893a126424b8a0c9fd301448004c7389763fa2632d0b718e606ac0e08c6498e742dc63581a718e540de12d831b04ba40da634c34120a20a54149814d2071317e8cf8c69033e317a8cfc1b5035235128cec4b3081131860a68c60a08f126c24e84991425407e49289890486254a6a8c33f203d351e24d849d092e286a630c14f03b50a066db8dc7076a320a13dc521073106f6021904683770a0413d40d9826603620d2cc611aa2351c0d281bd0375354663081c5035e06ea6a3cc5d036234fa630cc611a8e06840dc81ba9a8f35ec0d18c7298c335446a381ad18c1400619f804b009e40028cdc4bf0285464e4aa823f127d462624d90689443462451050ed8936126457e502d9c1a40b418f4a2192a243b48c98a20a0ef16bc21a9076a333122420b519785ae1dea8cacde51e8d1b5e01586d6a32708f449151918936126424b8b26a31f10e403d518d8262009c24380d8a3170b8416b8920a31344d449a82491239461e19283291291461611f8948a3073ab40ef445d8972117280dc015203544d611f8243123543b611e893aa087179c821859f1cd9410e01491351e9f0c2c35c4df3822e038c7a7912483cf460c0f38e3320850c2628f85bc83cf04ec8c1892d12de0b7c1ae8913230624b44e2896f139237cc82182eb130243b41aa825503ce07ac18481551289410e4e2895b048a24b223ec3350dda379432a9043011a11f28c1c2f512de37cc4e251819e7226d26f9c35d02760dd44898321067a0ce406e89c7128a37cc709872e9c33145c70c517f87c610c4204517d824e3dba8bdc5270c7945e62918170a0ff058483f517786d61a341a48e0d21d11dfe3bf816f0a461a8a8bac5b30c6a1a8a310c62104c9456e2438468a0570d1481550f386aa43ca77ed15b1df93b26764816b0d4545ce19e91549c3f095470f5171864609e28b7c04d04192996191832514c945b612f9156a2d704047f8516986521a628b1c65122c5459e328844908d145960708278a2c7196c2cd516188ce198a8afc43908ed45760708f64a2b7005c077515989ca148c869515785da3aca8aac35922753ba61a38ee89f470d1c7d15153868e0c7a8a8c5230b71387e1968e1f2249416e1b5868d1c1a416c71842ab85a60aaa82dc5a120b511f62c2821084d30d4c134430981ba0cb408b911b04ea11f4184511b865a037488d8edca29f0ce41af8f8c8c47188c2258264a29b0b44890514b84c20b1270ac17f06c2385287fc35121fd113622686248f670d54879864901ee1eca871d0e303b5385e31584a101c2385a8a4c2d304e943ce25e90f2a28f185c20a860ea28b0cbc7a85143a24a384c79c5119866a44628a0c2dd21863b7288cc7b10f6e4464807513f829a053c0ee513d882a04e289dc2eb06e9387e0718e1ea273058404f8210855303dc15451378b561a82575c34d06a22baa89ac6a70bad3c2e1c08383220e3c2a353c4b10d4d38260ee8e0903c544ce1ad8f8c8d4f16c431a86a0805312c435386a50b3e16c401443098e220c22898d0e10ddd446619a9118811308ac0444f4f8dd61bbc38d87111e9d3d8e0bf91029c13010c7b146b582fe1e8c7af81331d610aa61aa86490f663b420b9c2a90d6a05cc2e28e08a25f189c33d512d83d6382c895c20f009214740b751298c4e19f2893c4a91db9449619684a301c604827a2c4a901c63d12891c6ed0e4e44861a6836e9c230cd425486ed1bca19547088698a23f07ac88ec36721d9143e028850ea2371bbc3888274a2331bb46f28df304e237aa88bc35b06e9387e70f8278a22b1ea43658edca227003c00b8078a15712a419a90ab0ca9444600f80110149443e32d854ca11b442484680a6a21b14240ad510b852a01341494d6d824e35b2884c0150016029a883c0210026028a3acc6f50eb117ae06285eb214944160f8809707cd) (ReplayFast.packedGroup 6 0x1a342f682190e0d0e761fc838e83a73a1478e41c998020ebc5ad406180c207241d480431d01072618b804300c20ea4792813880c3075c0308c0900c2075c1ce81c901222f42030c39d1d0a1db40e9819d074e018455a8e9117612ad629a8b791d222f7a030c1c9074e0e747428bab156a2f2c03083a4874f072455a839d0eda2af45628ee315aa3a140ce876d0a763c7c14e8ee309221a3c245868d091e0e9c3318547026639521d3c459074e04cc5c14ad583a62b540998b7e95ab06741ce876d1d4204cc5c64ac5957a07241ce8e85074a2f2a55ec1c9073a1db40998abd179601745be4abd9dc6018c5c1439d8eee074c0e481d7033a0e745f28bd118123b6c0eb81c9033a074c3bb839d17a2302438381d7186230240e48bd103a62f940ce868f0d1a088461685471c1e1c145db829d0cc6119c61047898d221a3c0a683810a5213fa1cec31d062e2af41ce8789043208c45628bcb1792141c646841517992b163838c108f132ad43c48bdf178e2f742838c8d17c210547538b7e956b14cc29a8bca8f131a4434687890a8e17b42f78edf18011e263c48c450542276c283870517e11e265e58a3917910e7602186910d1e05341c0852909fe14b42a3839d178e1e245e985590786180c5e6439d958a018c1ce8be317d63b0c7c98be8873b1e246a6839d156a309c301879a873b0f1c761839d186e3104200879b0c06306a562cc071a9a3b0c6064abd9c8e30fa55acc230786304a546c5070a0a2fe2540c541033e04646f38e8294e70cf4352407d80d2010c0e4807c94b70bc488b4a3d884e162c7134a3b9476272c2ca89ac9477163c2c689ae9473141c1d68eb693b714d42ab470387560fcc28683a500020e3a37ec947125e09244c946fb9fde39cc89046db81be44c485f45138b8e1e7a1e0c3330b1a389a1cfc343095a3d0210bc0df216a05667148fec828b0d7c35c4047879a3eda01ac66b13b6011c01a81d11b0d00d601a8a3c808f19ac3328a5513b600d40238daf1bae372451c819d03ae35cc01e8ccd0dee1db46df854100c6046429d8a5a808f10844ff4035806a0ea4023866b042e29ca01ac3c113b606741d48a55008e19943358a3b073e01140eb83c3006a32fc65a8cad197a32bc137851303fa051437b876d0eba3a0464e4035808e0ea41cf80451cea0fb41e189db03ae19ac52a8a3b033a1b6c6a48d8b006a07ec0ac86fb0db2024c7928cd88db70e7c73a83ed13b6075c022819d07522954335807b00ca33846b984d5806a07ec04987030db6135437e8e5294b7338420a8dd48e07046404986d90e050e7e335804714aa0ea41cf4a3b875207441cfc39f14b5276e3358a551476276c027804514b529ce6448dbf0766372252dcc89021634a20d0d097035a068463149ff93fe36fa4edc9db147b19ac511ca231b7d28ee335804713b636fc1d48eff144732241d78dae93ff36bc1d58dc893b70ea404046a780561a9a4eac0570d4f06a403a43938a823a6a023c56b23d6146c3358daf0cd632243358e25008d09ce6b48d9502bb09cc684404793b60e4c2b585170a3a15a4332815d13aa2bd451d8f491fc23ddc35186a713fe2af45788a7315de038c0aa808f0b1e33d40238caa93ab05744ed856b0a2e15a43358a3d14923ddc3538a2313aa28fa51ec24f13b527562c78dd282bb276c1c9856b0a36145c28e85690a0219b4332866b147a296c4ea8a811456057416a8ab49503275433586650cda15a428e85170a3615ac1c989db147a296c5408a3705a236446cf8d570b1616347e14a8193b619ac332866d0ad2147428b851b0ad60e4c51e824f14b527564ed866b0cca19b42b4851d0a2e146c2b58393147a296c32c8a8d13aa2a0452549d58cca19b42b4851d0a2e146c2b589db0cd60e4c51e8a5b0cbe27541278a4293ab19ac332866d0ad2147428b851b0ad60e4c4ed8a3d14b618fc4ea8a8d849e28aa4eac9d5048e09341278a2914460d1489649d586a212f479d824f2232275252dcabd14760b7c6cc4a3d8a0228f452d8ad91476099c16c815c94b709648258a730b1a374a0aecd911b3e355c2c5858d007a057251ec24d049e3b5451149db872615ac2b3856914aa276c52382e115e5276e335851b1b5e333c33589db1473389464449db8ad6159c1c98a3d14aa19b4332851d13b6472414b856900820b5c52d82e11471296e03f806700d242ba52ac66d0cd636624edc5670ad6276c6678a309417415479d49db8cd6199433685690a3a159c28b851b0ad60e4c4ed8a5b14162c0c52a8a8185b63662505c62b1bad276e7a48fe11eee1a8c35389db15f62b1453c8af3147a2c0c1c481551ab5276e4ed8a4714162b2458b8a8116260b6c0718155011e33b40238ca093b72a344ed8a3114aa289452780e3011e0e24689804719652a3654682db15aa36ba546cd8f1a9e2b540aa8a8d07122a1a56acad507122b3a52dc3930ad6159c2b4866d0cd62c2c58f8a5b00e60b8463851ed9342108c4d651eb8ad202027f3c4bb1fcd393e214899887270e4c667c56b0a3a15a4336866b010236646b981b919110e4e33586650cda15a428e85670a2e146c2b591eb23da14041f68daf1bae0e4c6d7862b1ae60fb401e815b0dfa393c6678e2501023222712c3af1b7d0e4e6b98dd71b3200f46668e25072547b6493892f0b16374a8f5c6650a2e)))) (q (q (ReplayFast.packedGroup 6 0x1cd436c8093082a2e3a002c0c90bf206f400284e5019214f431f839100ae011c546867b0aa21de4717810d028f310c6008401175104360268cd0808f06f400284e5019230a431f85c50a9a14f41c880570d221a2c147867518022ea4283803b0aa21de43bb8e2f1d0a0e3c3af83ed178216e40378c3907f22ddc023909f23562d6a078c043079a3582064c1bd186500160de86910d1e0534064800509fe3a7c0868c330cea015c0de8147002603c2086c057029a1a3c34884ff002605bc74f81bd021a073c1c885f9117a0f345ad41cf80ae073c2fc885703620b9c39b8bda839f015c0de8071028f427c2fc8856821b015c009816f04ce0e445fb8c2f0c321b1c5ce828701e2427c3e240f1879a01fa002c523000a17d40de85f9185500160de85230a0214f41c88005185615443bb8e850ebe3ae45dc8133170d00160de80c90a4e140429e837b0722015c2bb800517ee2fe42a886190ef21ddc3b78e85028e22ec42a875f17920f345d78d63213d00160de80c90a4e18fc210839100ae123c002846f01ea18fc345868d08e611c433d8b21163e291c58b8b1d059e358c35684a109822f6c6198c430eca06c4228810c800b149c28080c9037a0e4402b8c330aee14f41bd868d0aa21ddc74287850ebe3ae400286bf0c322ef45c5806b039e190459080f114ba0f3410c8b57032e06c45eb41cf96363e5c1e68b56800b14f42a887771d0a001478e40c98a7a18fc0de837b0722015c2478c2117ea11a428380c90a46149c6118c250be215dc30c85510ef21ddc3b78e85028e1d7c5e7867f1ac62ed2064c5070722015c34884910d1e122c345868d091e053427f81cf18463eec2dc8b6b07da00dc2fc80c9071d073e2f885770f7623dc474864119e106f61df83cb037a0f3c28e80570d221a3c0a6856109fe123c31f84690ff6116c5da87c5035206fc5e781cf17c50f3e1df83cb037a147402b86910d1e05342b084ff184e19b45f181bf0f8906b60d68ee6877f06f420480570a3a0efc1c88691063a1a3c18b814d085e211c27f854504660f3c5ed442f885e151429dc1a917b510be28e83910d221a3c0a68f9c8813015c28e83bf187d0f3e1108a28837b015c5ad83cf037a015c28e83bf2145100e2b084fe877f150c6b8439187220ea46778878874f015c248848b08163eec20443918752075602b80808397015c353842c838f015c18e831102d205bc2918212810f10c43f3405780ae3042030c49b23c9015e0308b5b010e015c0e58c32810f015c0ce86910d1e14cc1da8087070214a474b8ab50d221a2c76985590bde180c7238c191f8a30d2043c3b500b2015c0e3819d010e2f7451c80311f11021e02c819d0d82021c5fc810b02122e547248bae810f06741da853300b23b3a02bc061033a0e9c0ea80571686021c5e48bcb179e0e443378bd887232f3c33a8bd707763e4c3bc87771c5e3a141c8875f17262eac14dc04d1a59021e02b8bcb00ae06741d381d500c22d0c5e78529010e2f341df84031f7a2d8436b8bd2810f19d45eb8505076a01643c48051085e32345ea87770efa151c74286d517b21d7c03a8bab005a34b45c9405783aa0e9c030805705e60a6c5a380871d1e2d344508b4e810f015c03081d5010e1ddc5a5806303a50a6e02b8061074e075404387770eda3b8c59e819d1696018c29d8b5513b6151c5ac829b168201ac3bc8e2f0a0e0eb41168b4f019e19d459f840116ad276e030819d0f121b045a34401875a0e42048c6910d1617bc30185ff169a3f145a9408780ae01840438b470a52075429a819d0d221a2c0488ed30ab22d4c2f786030b7210045a6409180ae01840438b47074e075429a819d075202442a9850516ae19d45a740918c0617fc5a68fbd16a5021e030805703aa067451c8b4a80af07540438091076a015c7624091980e021c3b6877703aa14d41d3819d0cea276c0488abd05e6228255ecc03077a35d24edc3a70cea021c3b6877703aa14d4546819d17e20eec2ab408783aa0e9c04383bd07760ed460382f318062fc4450ce950d4f014418e8311114102462828c0c810f0e9c35381d5010e276c55e80870eee02445f84abd83aa021c4ed877d0daa00c44ea49db951a06744ed46a78d1e1a2c144917a810f015c0ea8535074e067429d8abd158a3064301808705120a1c61d8ba10a0a00b4105c5551e2e2752043c0570a763b8c5c485351e3e302c6a186a716e2082c61a8f830eee3a141c980f7177601ac02b820b010e30d472d8f83019e1df45d086d5005a01d2562cabd03aa3b8c3c4819d0a6a015c78f83a70a8e2b5476386a715b22bbc5628f9315e62bd41058d2b16d12bd66958c1695e714a4348868b0512057c61b8b73080e1702577c1d5033a015c55e8f1915a92b6602b86a7171a30745ba860300ea00b45d182870416377c7c187771d0a0e4c07b8133177d2b563c485471dc62e0c6078c030536180c5d88d4300d6015c353807516ce00b40438ded172d2b162ff8f82957b1e240288e58914335bc7c7821283ab0e9c0ea8c32874f01840f18563074d21e60e48c10874f053428e8abd17da1a44347878909fe304418b831b18020ebc56282c5074e15cc45082a117b50e9e5ec819d063a0c5c2b78573074e08cc61e822110f12b163358c28957b01845ad4ab5876a016478c4707805600b45af43a78d22) (q (ReplayFast.packedGroup 6 0x2bc1178b5c80bb17bc0a3804700760e4402b829b1856000c5c280b717a206a40788b508007143402e842b018e1d2c3a480030f0238bc74286dd0e0602d426e823d0b2d0a6e0a3800509221064117c03b00ae02dc11781c301e22d0a117c1ab007502be24880ae83ab011c2f78391186614cc2838d30839f1a443459150837b099c81e4047808e051e00291ba808f051c02b804717ee147434786910a8602dc5e48e9f007606a42068b46828f0014064c4910831011e0028bf300760e4429980471702032439f877d072207040e1860317ba2d1c0418a8d0aa1011e299800517e600ec1c880570382070c0d5860317ba2d1c5e4804300ca020c15c8a8d17f615443bb8e850ebe011a078c0650819032602e8f1c807700ec60040b38a8646ea049c56d10ae100a01dc005074e0e4402b86910d1e0534059803b0a3a03241f98147147d00ee0598093007600141d3839100ae1a2c0788527037a14cc0e78c1b08a2295c526858b1dd9073e6628e1d03a906f660a8c2f07e6114452640f181661434049803b000a0e9c1bd839100ae1a44347868b0d1a053407881bd182a0fcc528884d1092294c1c78a4f0b0e13fc39885f30a5a1db461686bf1d2e151c5e88c310c863ad20dec0f1016600141d3805701920fcc2fe8a4e81e302cc2c280050c2d02ce0028c1f000a0e9c1c88057029a02cc0788527037a1a44347868b184630842dc855d0ada211c27f41bd80ae1244245848f045e308c7dd8b6a81e3024c05980050722015c078854f07a629042288c2481e3024c0598005074e0e4402b82b7039e1144520885107aa0f4c1c981bc8167024c00283a70722015c14d80b3056e073c2888451148221441c98c2b037a03c21c9c0570d221a3c345814d1f76148c5b684ff0abe16e215bc0db00ae0c44245808d07ea04c452680df13ad02ce29982b70c0602ca15bc0930536015c0e7845112510a6e3388c33045e30e402b8fbb16ed0a3e74b91ba83ab14cc2fe8ede839f015c61b8fbb16e503c61c8805701e23eec5a9805900621b4c7724147909a100a049c0930193001460f4037806e0e72049cba9000a0e9c348868b01920fcc1fa80930a3a051c0de85b90c0a46ea0dec51d0722015c348868f029a06f427f85450a862f4c0e2c3a3186906f642383d11845051e02b851d07221a44347814d01e23eec5a980310a7230d42a187c509fd03c628e83910d221a2c59d8b6f006216e4302853916e1024e1fa83f3012603c40ea814716da2cec02c8fcb1471051e02b8fbb17ce2d4c0848ed9177103c602b804d000a0f5c078911301d503c61fa8057009a01e402a81270d822db2049c057051e00141c8868b021a0a1c2918c37039e024c1eb40c9975200141d38057109a0e4451f804d0d221a3c0a6807d07ae1474201407d89223ee403c4047962a2eba002c39100ae001415b8047019201f45fa8be303822f8c61385050a6635343bc87771c5e1db47428401077e2e6c5a780f1179e38f43c38bb481e3018c2fb817b07262ed414e84591cb901f60648047072201f41e680f116b614cc6a687771d0a0efc60040f180fa0f3415b81bd213d01f606482b7037a2fb403e81af213e0f2c5ed407d8192011c15b8c0109a214142998627000a0e4402b868b0d1a0c6c2ab8a49149629143bc8777093645d46398e2f1d0a28a41aa8147077e28dc0268b5b220201ea023c005037a011c6108c2f0cce30c2023c0470a0e3002023c2b700ae07143bb876d1d0a30a414d8be917f201f41df8b57008e2ef43ae80f117ad0efe2998cca853700143338c44838b30a429982b707220efc2ab82b7000a07143338bea838b015c0e281af05360f2c3338b588797015c07843bf87222fa42ab807d838a06bc5ab807d17ad0ade0028c450cde30a214dc4d71685073e5248a410c5628aa049c043050e3bf2002c1bd000a17bc0e782b70536308404983d885370adc0e780050bde14f40de83910cea0f3460083bf16a22d5c28385510ef21ddc7178e8508021d7c59f829b16810efe0028c01037a30cc02c853d0722141c78c8500856f073c00285ef0a7a06f41c88057056e19d41df8bf7151a15443bb8e850ebe2ebc0238409168d0efe33a853d0722015c1df80470796141c1e7829b082a2d5c28087771d0a10ba280c5ef0722070c2aa442f8a7a102220ac5070bde14f422885510eee3a1459f84099f2e116466b43cf8722266a1e5c1bd077e19d41c88c2f1336114414d8b9c877f18fc247846f19ad0ade0e780050bde18fc0de839100ae123c610846901262d3c15b8bb508b6070c52142b797ea00142f781bd1842073c0498b4f0722015c0e1863f091e11a429e868d1dbe292c52187770c921db475a8a37056e2f3a0e7c1bd039e18fc34041cf8192300400281bd0796141c2f7853d07222fb40e785510eee3a143af83bf213d0f2e2f7853d0722015c76f87771d0a1d7c1e58bad008e332c5a243cb872214f42f78edf0eee3a143af8507039e0efc6658b5a877f015c02383be80fb0f3403e43bf81e22eaa0e7c0630ee9024e0218bf50a0e14f41c88083184a15443bc87771c5e3a14200875f173634b45da404780860f341654005800a14f40de8391186630fc6008507008e30e42ff85510eee3a1420a8f1d00ba2e3a023c5070722015c348868b1f76148c2dc90f716ee0fb40fb8037071e) (ReplayFast.packedGroup 6 0x162c2c68868858309547a242b9836e067c6c242b78f820ad6041880c85630d6c746420b80260ea400d807b04150aae73e8454851f020c418420b8702288a0e7d1c91cc5071e1c2846882970d641ba9173066e20f479c8822813320a4012801b020604d411c883f06aa04cc24a83831e224732048c4ab1ef5020e04c80c901060e0c1c28091039e13341d58c1109250246614838307020e144ff84cf0925020e1c08091084227fc1c084cd0105032604c814b01920ee41d5828f190103260a5820b0192082c04c83a90036071c77a82ab075e3212155c20b1b750a6e1dd8c7c838f082c04c80250036004c1c0802111b20e2446483ef0b0a42647d940c9870213243b186ed1bca071c064414b84160e046d583811b4a02641d483810766052c63d428f8752052a057c0af21690a1e12c833f1e6d08be8eb85a68417082c3f9414b8036004c03d41498292052c362420b884220040eac4c903971d8c3768ff6828f0cdc52d4099813220040a381cb039f13442668c1f1bf9072e0a381cb099e37220e5cc291bf9070619b825905c63c1a0dec255055502660a384c9037a02643f383810ec61bb46f286551f6602342c29012837b06f40e08763038f1bb46f2865507f23eca0e0c147099102660a384c9037a1d8c04c88c6837b051c3f38091037a10e440081c70382201a0dec1470379071e21887ec83830cd42548a3d1ea2162c2408746812306f42678090837b0e046d541478fce0cd42548147037a0704239847511ce236422390bf01be0716377875108a907060a384a9038202cc0e241c1828e12a40e081c58ec611cc06341c188420e043768de5019106f63f987e7028e12a404c8763037a11cc40080c7818e13120dec475028d06be1a8836e828f10841c083d307aa03c600d80130ae601e2064c6551f6602342c283ef1fee231a063c4b90ff502ce19a86ed1bca41ec32a40af9c263eca04cc6ed1bca42d42288dea8127189c06d903e81230e04041cc011bf901f615a82b080eb15e42be823680bb139427785bc80af038406e89d880a328bc06f89d080770ccc2c6849b0d3100ae2568a72800700ac01d80031825011e32d84688007000c02885291cad00ee0158c1f0396000a016c3351c0a3eca015c07d18221084348800307021a3c294828f00061e24294802b005a02442fd8b510a862d52016c02b00760e4402b86030bf600b461a8bd5008e3eec7708098805b000c3c4839100ae150c6158bd11f763b845b6402b8722000c3c4802b005a00ec296805700ea150c2a38c2b17a23eec0d4805d0da101d602c80030f1214b41c8807517a22f541d2873d0e3e3e941f68bcf078a394203ac03b000614a402b842d07221a44347814d03520e8c61a8c2d012639442d78a46805b10840598b5080570e44016802b16862d540d583a2805700ec02b839100b2070c0418d4300ea00ac04c8fbb038902661d18b70810700ec02b8bd317aa3eec6638b60805b153c01d80030f12015c1c88547010601640e1802d17a63eec02e8d4a805b000c02c87890a8e00ec0168059072202644ea402d8a9e000c294839100ae00b402e8fbb1bbe2e7c3cd810d17cd02661c88ec680bb000c294839100ae00ac383810d00b9020e00187890a8e015c287839116862d640d580630f362d141448b5705823e4a01dc42100061e242968391092200ec041807d16a217f42818b4b082e15245a181ab0b9d01f6210800300ae014403e408380061084059878880bb2db45b08b75238a2d8a023c1a917a900ee01d80710842000c3c4805d0a86011a02ec3db00b900ee01d85fd00ae070c041892e8077015c00180830f12011c2a3854900ba0f1401d83910d1a30245e88c310c0206a452e8a590c921c12041c00300ba161473c877080bb33bc0014047884246ea01dc057000610b43b8849109161614210840f01321e240288381091e05348dd85471efa11ba01bc1b10a6a180c10540058be63bc2001cc110722015c002803b008e000c02e8c150a66141c0418c1b018e305c057803716d2170c06482871732100471787790bfe1542064c1c117c100de00283a70076011c001805d182a020c60d80c7015e305c28385330722015c24880371c5e1de40648ebb050e2f840d78bcd0a5e3eac60c40c98a0e00dc717877907f2306c3458b9908a22a0c593858d0aa1031e1c880571f76148c0e181c103562d345f08bcd00861c8c08681c7183a06f45cc40af83ee011c002800300ba30542838391182e02bc60c85770be2031c5b483f91c5a00da063c003000a017460a803b00ae01240e181ab169a2f340348078815f000c0028c170076011c02e8c150a0e14cc1c88057038607040d585ff169a2f845e687230a9230746b18bb30aa23b343af4083838607045a6808317c1017600291bb0006001428e803b00ae1a44347814d0a8613fc00986910d1e150c74f8491083202dc5e681a900f22d32001c047007600141d3839100ae1a44248868f0d1a05340a3805d0a3a150c74f84ff00261b8405780030bda02d6062841880070c7418885ef042602d41f98003171e02dc29d8ef716b502d606480b717a606a477b8b52815f1a4434586050b710176023805700ba0fcc1fa829b18563eec5b6405d800a0e9c1c8805700ba073c14d8c2b0192180458980f107ad01760a3800500ae075402e8fbb16da))) (q (q (ReplayFast.packedGroup 6 0x70c6bb438184160ce48aa800109e20d6c0f59133204d082e105813b0f81082e10587630dda1f2419890bf0fe50ba619890be84170244400820b0842132215bc2f51e850ad66ac81b3036e067c6bd428f867a3e32105c0012039074e3f6880d0b2a1f22078c6c90d31024600080f1203900868e08d6880030004400813d00410096250844701c23cfa010c001100200842558025087e02442d783810706441c205402183a6008414788ce81e31344078412b836a067c0db8c6a80431f040e98001100203c427b84eb0026008426680a5041617046fe812b011e1f22095c38102562dbc1f98b64841737f4188831d000608320e9c001100203c4266868b1bf9052e69f81a918b904ae07884d101e22da409540018b8a052c01280010fda17843e68357093247320e3c2f52199052e0128fdf102504b60fe8cac81930d543cf40b587aa3dfa000c0c907da00942f783830702052c30484b3038e46742058dab1b76373405a85330a0e04b46b48fbb033a3b7c5e187770002074a0a5c0250bfa03240128fdf0b8a0e4425d814b093a1e7c26382f90ec61bb41e88120829700947ef8391097603242e2883d09361e7c263835106aa1d8c41688291bca20d4175814a838f10d4012409998f60264640412d8a0e00f40db8bc2819300941c1838108420e4c064919d056d03262108025072616142d780c9025a04ec105880d0936071c34c420b884200941c985850b5e0324096813b1fbe1e843d6820b10ea22e411f841b10f9082e01285c509761acc1a883570bc221da0e3c3290666218a096c0251fbe171441f883d103612ec24d83330bc21a6440e87a106ae3c82064c02508420e4c25f80c9101902661d68c8a804b009436b8098804b026401284cd0aa104ae2668dfc816b0e046d58dbb075a3732056cf6d1ed502ae1a18f40813313c427b85ed016a00942688025015602b41d484430246161c40084210b8a13243b087ad072212ec359834b06aa44f46fe8477020222ac0418098815b02ac05684430b0e0e3c091c4b11bf902b62e28431015a10c4400842109921d843b187ad1bca048c09d8391056a12ec3598839106220f417c8f508247200426487610f5a133c40984bb0d660be43f9880109921d8c37690bf0f8102b60558801084213c427b85ed0b8a13243b087630f5a379405684cf028502b640080ad084213dc27585b902861c1c6fe812b025a382c1ce838509761acc17c86988157200421084f70b8a13ac3458311063a000c05583c502860f0405685b90e3d02ae400868b09ee13ac09d83c5071e10c42dc82b50e0602aa056c6d10d1617c2012c0f1004a1b740a14087866207fc0914025804a1b1c1058086804b1fcc0788801018e02b427884f70bda0d6c36e86c70842171489e8813067a0d6c07888010aaa009400d84bb098e1d843d686af0c7e071c89d8102815b13c427b85ed06b61b1c36e80f11002155421085c509d6009400d80130b7212dc1c884bb098e1d843b187ad0dda3794357863f038e44f46fe80ad02060c6c188870305d20bac86d86c51e7217da1c8c39111f91b7609d86c70dba03c440084cf0b8a082c27b83c10be213ac2dc84210e0e1c8c1c28dd28e4703c440086c70dba133c10584f709e217b41e087231bfa04b409584eb0b72382a391c0f110021b1c36e84cf0b8a082c27b83c10be213ac2dc842106220c74001813b0e3f30e4383820f07091c1e45b91bd11f91c0e001831d0622083a1e0c4cf084210c42c388bd117e2304188831d000612ec1e088650142083236ec0f10daf031c40046c781e2200427b84f1018e17b405ac383016913f636e8806818f3f7c1b58551092a031c8418145047218fc27e84b1100e1b743fd84b909861d843aa86c701ee1f62363ce930fe513f6063813b056d031e3f086d7097e1a348cd85870aa213f42fc8495018e1d8c6f286c689fb13f487481428d8f1fb440686c71ea11b7621387ec8db30ca47a846d79fbe201a2e7c49d0b9d1b561768f5e8da70cdc7d846d1892a37f2363c32706520c8c3e0880d20ce1f4a362c83d224a225a360d1ed084e393a35fc66b1fc918261c183810c1218148ce46ada17e037c76046a79ce60dba2fecee91e1517ee1b6919a8bf30dac11c45f79112217c2d388228be715c403d45f18936126446745cf898616f67148f7e8a73082c29c87e68b0f12cc6fe455981ee1b6a2abc2d902aa095488d4555893a126441845518d1a37f22a7c5ab1e9114f61a385ad0d450e4e25883928a7744943a984568a7315b47ca453580e60452297c2dd06dd14b607781308a5318fc65345118b5a3f32286c5ad1e9114161a4813088570cdc21545018c6e13be1a1829486cb09641b290ca89bb19c40f044cf8d1612d46fe44919fba34ba217ce03024110ae12c82e3052902ae418883d09ee13ac0098381004202ac2e0881b1e8e16543d48db5197a1d341fa84c8882b0ca4837440984b20b8c1ac82c2880715b430b440185e6057c14b43d59c5213221e8c08301be23821e7c35723990f2e1a88c72878b0ea460883810036004c03d81c8877f1d8c6f28f38874f0d9484843a581be47a21c9c38307023d821c8c083107d03c61c8843707020f540788392874712b4269439d91a63d1c43a439387020e4421b83d28723082c3f3438f917e020c4174385870a23342ca886e870b) (ReplayFast.packedGroup 6 0x11d42b686788a2b125c26245098ade185227fc6eb0f4213da27ec397013a102a27bc6551f6602342c28fd6854336646ec82a11b0d13c622384b908bd13ae18d868b0622000c148863c899f012c66483a10a4a1aa2000c00118d112de00091de891700046a841ef800207ba233c00120a110fe000918c887b000481643d5800240e21e8c00120850f1600090ee8053000401443c3800240121e0c00121e1063e000818e873b00042e9439b80021e521c9c00121510e460009040870700043b4437780023c6a0f9c00103e50b2e0009032858700042e642a38002418a14fc0010bad0a760008ff4845b00042ce422580023fea0e9c0010ba907360008ffe839300047be41b980023e020d9c0011ef106b6000859a8323000475141858002186a0bdc00109fd009e000802682f30b9c73140f1893612ec078415b89423cfa08fc0450735042665182c70325031e53189f1011e2b2a048c04f1c7d01fe2a281d12115018e020813080ab4654393403989524762017c19f036a2d0a009c02f1866004c33b8c28806b11bc337846a805f30a4009866f182200bc5ad83b500062f1401c8509156a3ada017cc450072004c02a86ff18222f6c03380130072000c5e2802f006a300477a8b770dbe2dea01ac06700062f142848ec318863e4c1168779019e393401a8ba8805f30441d6802f180101566228c1100062f1418e8311062e0c6c2478bc108de116c02a8bdb059a1d9c15283ad0762300460f83c3041e30e40fe8a6e80ab304400981cd00d2290c03f83ad008a300201cc003036e2f1201ac003178a00e433a8c42805f0114740401397da004c5ad8063186600d46088003178a14240dc802f076a3adc3bc8c291c9a024201ac003178a018c619850900aa00d45f6801316b606e4622853118220ed475b810902161ddc5e08ba91d0a033c7948f9680c730a4031866b1889018e0008055006a2fb40018bc500262d6c0dc802f0d220c6c24786711886333437b876d035a2f6c0a785451cbe1cda02acc11000201540a7801317da000c5e28691063a1a3c188831b00c630cc2a284ff0a32146c28b91a31886072461c820f04de07f452f409182f6056a031c53300062f14284801316b60ed45f681b9005e3adc08587790eee30a45d48e4d1d0a056c7cb826708b211dc09e80ec80ab0a745f68003178a004c5ad81b9005e0c5c18d8bdb01220b1201acbed00062f140098b5b037200bc01a829d00aa018c5ed809198223ad43808e4d199a310c614866502f644346194063806a2fb40018bc500262d6c0dc802f0d221a3c0c2819118223a7c0318c33076a3e12031cbed00062f140098b5b03720c4418d85190a36468c62181c904de28aa02ac31706360b1403782c6806b2fb40098b5b006a01bc031403598222f6c2a08035188a2fb40018bc500262d6c0dc802f0d1e1a3461486671886333437b876d02f22de45e0806b08ce2e3c33182250a8e30fa01acbdb00aa2fb40018bc500262d6c0dc802f05423a843808e4d199a310c60880350e09018e0848bc0806b37a40e4401397da000c5e2831d062e0c6c24781b3002601940348067171e08c45ed8c1117820b0c10f829f006a3114237845b1545004e0018bc517da06cc188831709160c6c6148063018e02443358671058a0b1c14981d105963c3c01f8ba90262004a063c003178a09bc3388c428123018c6148003178a2fb40d98311063619c4621829301223c3c3b98ba91e123002048c0010cd63114348831b091e074472f8f8b17b5018e0008c2900062f145f681b30d1e0c44346831b1866031c608853302f6047c33380910a2a0a4c60f8c010c060ec40318045159222145ed854b0c2e198c8b18e6a82f7000c5e2826f0cce310a08fc001186630a40638c110a66000c5e28bed03660c4418d8667012214541498c1f1802180c1d880451592221430b8ff51cd5031e6198c2900062f145f681b306220c5c1ba831b188a19ec7618c01023e0b1c0638003178a099c1368ba900823aba08fcec31802000c5e281b3063a1a3c188868b023e2ea4020817b04ce18f4077851f019e30e41078bc103fa0a8c16e8a6882f7000c0638bc4823f000c5e281b304da031e28a8c108123000c5e285090366024472687790aa628e42ff8c01078630e2048c003178a39ec7828ba8806b000c5138a9d006a3aaa031c003178a1424347868d1822018c7da8c3f0a8e05ec7e3829d22c22f0202bc0df023d014618c830f0521004e02b80508003000404888008003004c3f08001018e204a000c4bf00020ddc1a887b90706203424d83291fde473463987630ed618fc29b8de50e5a41a434c841506de189c30c85850bea15dc28582cf05ba0b84403876f0fa61f143cb8fdb0ade19340e986110cfe11641c7c43d08ed0e0e1c184cf0f810e1624e8fef1ce6020a1c1c4bf00261ce21c0c3230a5d082e1b784991fc5048e32f86d481070c9c0d740138002004c73788128027024440080830fda12641c08013100e082c00084bb098e1d843d68f3521121f32041c13b0f82020c406868b02450e06009809110020004210812909f905be25d8f3480370d5c2894013803613c4105833922aa0e0471d8001002605bc17a856f0c2a463c0f1416f84160ce4866801b002601e4278820b067245541c08e3b09d60bc40b787c50a7219dc095d0710256)) (q (ReplayFast.packedGroup 6 0x17c0a6823901d621cc0fc82e1014e0802075c7bd004600bc35d833f045e0db41248223014e3fcc425402380be1ef430d802f059e004401180eb08a2189c142903f0d0a17e43684451805e054c0a68299061608e401782f308a114161a8834d11f21414453461b859e1ef4193802f05ce229c1a6836f0c361ef2228c4a9059e0c9c276801100461b7c7f983a101d61b1437b8351085e0dcc37c84511b5d1be6461822f10d51bde468822f10e51b7e36f88f5049e216a36fc2cf06a21a140418209067e1c9c6f288db0e5e21aa100c84310820cfc10046c582a6053478644fb8cde199c14b405f80be3f7c02f836b09f60db4017868d09da13cc0a9848b0445198622380e28c371c9c37690c111bd14de172861a80bf00bc02f82cf0d760cfc05382e10f8508060a9814d01270a4c049829080bf00bc27984fb00be198c17386bb067e14dc0a687bd005e20240fcc351064e12a4330405f805e080417980230032017c08187bd029e0534362833f0dbe229c47588f910b2192407b81f88dbf00bc407868586a21a12368c0df11c51b16017805f0f7a1fdc29b8351064e0dbc39287ad1da21f52342c32702a605342548373205210ba100c02f00be1ef4193814d0d760cfc10088eb114a23b4254834d0cc30dcc77c842e8403080429bc8730492029c42d420186a20c9c0a6836f0e4a1c9c3d686ed1da2229c430802d0caa08046ab405f829e0b9c02f82c8893f0ca48088696880b14dc1808e1686e737bc1b74209864e082219dcc891a76041469440a7880a0cec16780e90fba1a1414280a70f7a0dcc40780830e4e127c3f740a786761a1417287d50f8e03a43ee84050c4e029c40484150e4e37948ed849b0cc1029e074833b0d0a1014142828b0022007c053468581d2101419d87cf0fba0bb4334802f0faa1ff41a68fe5101e12ec1c0872b0e9a14543f74661827a1ff2282c363029e054c0808660880b0cec179802f05da0b3c07487cf0faa050c12a8f671012385c3f740a7896a04c4053905704450dce346836b1c19028e05184048677318489f80e90022006403d857104450cbe25a850484471f743e3824d100507e6699819f1a6903a61ae80e8825b088c1108cd881d303a41b982f503f204b442041f981d20cec017837305ea0bac0fc812d829e053409641f98d0a1a2c346814d1086216442d8853108a0cbc24d825506aa2ce45e281f903fa1c6c86e437381d20c441ba433b81d20c447d8412d97b6067c5e240e982a2054c074833d063d03a670680e910e20cec40c833710ba450c43540e99c1a0cec0748373029a07fc09643738022470a074c0e91c1906966a281ab1ad5052e6a981fb196103a619d83370f7a20243e784a9222a3eca03cc5b7068e46d202fc14f0032008c0a990d9020500be3e78023002206940a080e900be00640a582cf06e20bd41b982eb00f21ef406e802f10b2213c1608844805f053c0a88153029a0c7c0178b908297008c00880e900321b1403c86d11066205c051814a8da3004400c86c500f203743e1814b829e053416f814b033e33ea362c14f002200640a690e3227d11062209022834b06943f744dd8c9206f20d2c05f09da053c008802309f6054c31e80ef09ba04f436886c506c6420c36388090942069440f888d1132430425e86eb085e1eb41678f5d1e75069631581a50f791b1602f84dd027a1b4436f86f7065218ac40f887f21821b1489146f780be202236fc6df112620ec35488a68dbf1b7c81f881e8dbf1b7c81f88248dbf0b7436ec2551c2d1b46440882b116a1b44251862b0dde1d447b288b30d8e227436282c08d8f053c0a983630202197c16645378d8e3ce226ec0e10f9d101641980dd111506960a78d03029a33dc16e8d0d05da067c42c853b10b5028e06f80e1103d017e02f84d108ea004400c807b0fde13b477f802301de053c0a684dd110a028c06f881f1ece101433a8671034a210a26ec4d108ea004400c807b09da3bfc07080a30fc9101623a8011003201ec0a7814d1ece19d426e40a38146101468d83b91a1d10161d783b31a21028e6288c4f0756314a02fc05f1e920d243e784ad0022008c077813119921fbc25684d3080a10dc07087e90a6e1f9202fc023002203a43e7805f10660384694405f8046004407487cf09da0cb436e80a301ba1fbc7f587e90742053c0a68cf31a021b6c3568c951a26017c0d1808f07121be236ec13f05ba1f7236bc3470419028e008801f01463ba488846d19056449445746c9865a4502363c7ab0e5a0e02362c2d305ae220235dc0110046054c0a6909c8d5f1a2c1a48e0c8d530b4470f461b82fe398a035c06b0f49182651d893f128e162c4a445fd86b617de19b83748be308dc87d83768baf005400580a48bab096479e449f8dda43020f0c56303c1120e24f84828ba711cc2344185830a1ae22e6c4b90a29170600e801700011676847800f1d01166e1f18349096a16dc70380a1201a3dd471145878b6e40222aac4bb092e1b2479c45539cfa115a2a8c351070102f60f58095017a3d52217c327085e020a29dc3510a730c8c2549140861312d47a48f670a5e0c2221bc43709a514de1c48d128a6712b435c81850d75082686190be81c7128c071853a840f081c104831e8a631ae4706829e8a5f0d1c7d18f771c6216840bd41858a8e38c42bc81848a37) (ReplayFast.packedGroup 6 0x12ec344837906fe0dec1be872308ba2fbc669462b8f7e1cec31587308e8f125c3f8462b8976153c391845d0c550aae1bc837f092e0aac28a473f999213aa39ec34d00311cee08288110bf21fe239ac44b01f603946fb41c5838a050a391c49709322312182c37f06fa1314182876105fe0bf4242462b86f20dfc1be8bff17fa334a267c32305ba0c161bf837d00320c0c1828cd2820b04143f8445f849a21b222ec349096a133c197804f1f9e0e8429084ea885719d435241058e6210ac1bc837b08ba2fbc215845d08b207141bd810508ee3012082c42b08ba125c25e837b0c5613141bc837f06f61d843b187550e9e117c08284548c5730141e38b4887ff0b9c1ff445d892e12f4344837f06fa334a215c1c506f20dfc1bd845d106e12e424b85cd0ec21d8c3aa874f08be115422980f701b603843138827104210ac0a1445d8e6a1cec39181c511e612e4250837f06f618ac22e85cd113618fc3b0875508be03d407b88ad06c60b9c653445d86fe0dec22e8e2b0b991c8e09d84a106f20dfc39184550e9e1d8c2e687308e4712843158687038a0dfc1bd837d0e7a220c44883290972145466987610ed60c0c3aa872d0e451cf639884b90a2a0dfc1bd837d0ec21dac3aa84850e5a117c18182fd01ea03dc083836f0546227a39dc1c506f20dfc1bd88f111f612e424b85150ec21d8c3aa874f08be115407a80f701c222a415188948e6f05d40974735a2ee2042398c1c50ffd1bce77a8f05065d07160e286f28e47117c083836e8e3f12b47e94707818a16e2382c5dd0876466426946f7894e1b22315c37906fe3ce43158e8a8d430e6413d85250d4107160e286f68dff0d0479941c586f20dfc3f884a303891be612c88ca8def04f43df41c581be071486046f3827e1f7a36fc4a906f20dfc06f81c51fed1b5e1f583d307b601140dc44cb899605ea368c475086d1b1e77d84168d8b162c7d946bb866e3a6215cc12722de03ba0d2c2b903491abe3138de523111a9e12c82e503363cbc013420f83d60c3412f820f1c16012401344ef89de36cc1d78dc289df0eec1da8da487ff096427740d387fe034c730468586723e3230dc3611eb5056e79c815b0f5211fc3a685148b8312b433a866f1e9e1a921e4c045079238fa011c35f067a12c401145b9886616fa2bdc2f101d914ce21981288a5f14bc06e80e1141114be4f680df158d00a628f857b02f5004600880288a23004428840238022008a1e1c011078512de008852e86130044184443f802214ca1eac011096d054e008815287a3004421f43c580220f521e0c01107a10e7600883c483df00440f7439b80220f021c9c01107390e0e008839a86ef00441c942238022088a161c01107050a7e0088376853b0044161414f8022053a14dc011053d08b6008829c844b004411641d3802208920e6c01103a5072600881cc837300440e441b3802206e20d6c0110365068e00881ac82f700440bd40278022009a074c5852091029e2589136802303a4053801104921f72053c7c30346029a074c0e9034707dc00840ad9ed602b414d8dcc834306846be8d57034631da11ac0732125030e0c080c3046900a619e80288ae3402c2c28e268a2302fc05c8027078a45b2282c1e30086077215fc2bf057a0c7a0a6c14d004e07c40c8873b032d13f63298261058d13e624387a5026611aa279c2d90a6913b62688dba89d70d248df44a5801e002c081415982b23dfa228c2110a1e0fba1e1c3c51fe107be17381ee87231a3c27542078006081a154c4b309f9015e2518056830b0b4c15440b7816e06121b2c6051c310c7619c91168597003c2e042a385ce0d92017c315005d0a162d1901484730cc46f9422381360e420c7c4f3031d087e1a08d6c8403406c84641ef86c20f0a0ddc27b236506162a491c682a70e740f741518a2e45620a7c2e7054504b600181ba80bf0d1c82d402f863a0b2a011c1851cdd007e1af823880331a9c26240118f8e13e4279814f02a2054c00f8011067246d401180190b5a01e42f687cb026e04b4671821f1b19006609d8018804705440a9868d06be0c7a00cc80902a2053419c820d011a46d42c28fd50f7900463e38151029a00448da86f3068e0d1402f802f116a08044154011803e1f1c3ee802306960a142c285ad0b5e1f2c0a780110032053412188090fd21f0c19484a50d32088c3d5872d06de0b3c03d81da8047008c142c7cb048e200a03cc68b22a5008e2c285ad0b5e1fa40a8815300f20c7c1a2802280f31a3400980790f96088e12188090f860ca425285710d3244fc3d582cf201d08068a188ae803f1f1c0a7801f018a0ac200fc7dd0f8e0db40a682010236088c1a38511003d088e100811b06da008e0118142840313e42768151029a088c3de8345236a083405082010b71088e3de83670d5d08060a88e3883f3129c8ec40eb85a209548b840a5868e144203cc351069e21ea00fc011003e03ac1118079014903ae0a8814d01d61b5c11140eb82a2053419e820d01d1028e19384a70241017e440802f8f7a0c9c017849d00be237c44991250dda1d8c7f688eb0a0a450202fc05f1116028c6f182170dda223439384150d8e21fa02fd143093a028c6f186c90dda0d343b188a31fda1b1c46a402f80461ef4477888f2286235a011c05f08e220243de802f00461aec19f830b04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x55a061cf770185003e2588e0707c616dc249861d20a63c9c2928e57001e113a061c6b90c9e0e0a052c0a51fbe030c0678958818726fc05280c3131e0da410040cf8186263c0528fdf0dfd029605289c3097626f406789c1027a2444061898f06a211e4364845e819f270c0e289110186263c1a8821b059e030c4c780cf128614ec17082d712da24ac4bf8093867e057c12c8092838b02944e184bb027a26f2061c0a5027e26f425d89c31c6625647ef89bf0482250c4ac80a50976270c82c89bf229e091449540a5814a26f406184ad027e263c0e289c300be250c36380a5137a030c09f898f038a270c1b5843f068625b416e813d12223d644ac834f0435071605289bd038a0dfa100c24d1285071606180a5137a04fc4c78351073e25b425186c8818702944de837f1382030c4c780cf128608044e181c51eb225641a7908312fe0b5c10dc2091365080610089bf06a2033c4a180a5137a13dc3d88f350d6625642e28e368403033c4a1908112b202944de843b04360d443d886b30b8a090c284892a819f09344df822f1352106c26d40c38606029605282b3018609ac06789430402270c4c781c5838a26fa100c98f137e0d442cd89a90932109c8de85130b8a2564094c36703d63fc4062807904760af406ac0d50251033e135898f0d8e030e05282b30a1a250c05282b30276263c11f824912b224ac20d85e11fe203140618f6902060804067832e85670acc4e189c104d6263c1948fdf137e28f44d485eb080d03a624d80f101d24732159c9c1014a0acc135898f06520c744df8a3d1352091c4ac83671fe2031481580cf03d602f425980a1068a15c4118820d084201bc72d8d40863b09ac4c780a520ee42044d48959063a1084211899d0ada0d44121892b08fa161430885c50d661ec43db8de50e5a46243138fdb070225b223ec32901e10c7608283510652126c3fa84c7237a1d843b1876b0b96172412187ad1bca1cb44958f3b231245a41b786190c4e142c2c2876f1fb61e5c4b682d10c990ace4e08943066609ac4c7824d137e08fc4ac841b135209c62ca80f084d704ec05241c586d2101a094c06f020502964888129038a270434583471dd226a405289c306d602a44d9826b137e3fe43b186ed224a25b431d85e30a6109ae39d80a5825207144e08ee91352478c05289bf1ff2109c3b087ad1e6a25640f5836700f23fc4062826b131e390c8de426b863a0ac403782b2814b04a40e289c11dd20d1c2d6853d04d625640f58367014a382c03c852700923a9430f81cd046d09ae0e289c1025226cc2d68ee9135224441ab826b0842108c4ce827112da449437587ad0d66171486842718a7a16b431d86330726054c2af860c84d707144e08129136616b48f18911098e1d8c37691251fc225b20e2c1c5138618ac26f898f0dfe071439d421b8dda1cc20e2c9110252478c26f898f038a131c10d87630ed625643768de50e5a384485a8deb01060cfc138896c838b24440e289a923c602cc743421b86a2244419a8687022e478c8de84c70486086c3b0876312561c6c3768de508fa057c85a8deb04d625b20e2c4bf09fe26fc36f8959028604a40e2831c8dbf24440b787ad0dbd13fe26f898f06a204a448884ff0f5a1acc2e290b289bf04a419c835d06ea071639182f112d904a609489c30e7e263c4a186c71eb2136a094c94323c624440e2873f131e250c363873f131e0d444a181291382244482b85ab068625b426f87ad0d661714124860f0ade24aa39fc9430e7e04a44e0833d23c226fc25886a50d1609044ac83e301ae3fc239fc94323c624440e2c9a90b4e1bb4743412992220714094873b9fbe270a094c911025207164df81c500751cc67fb89b28253244411789a909fe10d420d87ad12b20d5c35985c502511c8e4889143136513de19a86ed1bca3d4427b89a88dff091c4df46df8ec21e72363c24d137d18ae719895889ff1d8427f879d1379146625486eb0f4213860438fb289bf1bac89289b28947128c4d944d985de17f222fc39f12d9101e123895886ff04f44884303827e26f20e2c3350f521b2c85f89b2820b0c0c082811b03890df6193906e8607117c3988105093a0dfc1be840710161a1c08b8cd309720c0a22fc105080e202c22f86df11c9101e26c873109be13243b1874f0fe21cc4203810489bf008c39887eb084e3f7c40244d988be2042267c5250731117e3988105093a0dfc1be8689022e12ec669440781be101a229c65b0ca205ea218c2e30bf910161f18431082d0aa621883e31f92124c154844b05850e5616e840486f706e409c43799bfe03aa04ec6b30d62171431f86c6809f0d240278f750e7e0cba04bc097013a009a182c5190a2e13aa181c01f0ff10aae8b383d3072a0e4a082c1050f7e1cec398837b02760c0c3ef849b06fe0de425d84c50ec61d3c22986270ed61cb415580db060a1054167845f0dfe1f5a181c8b109360dfc1be86890976334c17e84c50ec6379434b876b0e5a0c0c63984e109be136426784150f1a18b21bdc7bf0276202c39d873109760dec06d82ab0fe1117e1a883810fa1101e1bc837f092e1152027c04f19aa3cc4275437b8fbe18ac3df87310e761c8c815832f09761a241bc837f06fa1d1c2628cd30ec61d3c1bd84eb0c4e114c22f88dc86f70de41bd840717dd1c8e39d87310f7e) (q (ReplayFast.packedGroup 6 0x196c25b406381a6009c0318351234e47347f7876b0e5a026c2e2850d06a202f42e38e3701830d441c0894c817b0e044b8409b80c6034c8d380270a1a12d48e7902f09fe0d441a282830b6604cc326813080c7018c4b2898d01a6262c24c84bb004e14344c98ff9084e1d9400d86e912a2038404d823b12ed026e169806da17a0442031c98d01a6262c24c84bb004e12d428a87610f5a14348e7902f0176264c27f897702de0d544a88283018a02f407f83c50d8d009e04d815b01820d4425d809b00c6034c01389b9135e268c30e876b0e5a0d2a013c0c10136034c8c8832906a212ec1a28fef079603c400c876b0c7e1614167872d082a039c6ae810111960b24036831904be009c10940e792fa15544b140c1813612ec06991911316018c4c48423098e1d8c6f283168137018c069809b132e273c4d889a5084613243b5872d017610544c3409b8136034c8c88063017603044c282d7135e268c4dc8389037612fc073844301b2257c121893105e63642073d191018226e44d789a30712108c6d540c19fde1dac39687631bca0d44194906902c245a204dc09b01770b9c37c409b81a6018c0dd898b1312108c8c889770372032431f85c5013604cc07d80e707d5026e39a83451fe207d431580bb0586030423783c5013642b20b0c36f011716143138fdb2315018e23980d32322018c6ae808b132e273c4d88167130e40bc1428415069a0b5c32d872b093e1dec3a686270b0a162c26489cd0842160c83a8fe901f5022e0318d5d08e6034c8c88345097606e4262863f0ec61dac6f2872d050a11b42d9808b062e0d441a5832922d20dbc2c281611c160f6416d84da86970e044b9406186a20ca4030842101d10c5e4c689951e722592142c47308da16cc1a2864d22b604c2031c47300c60404781406380c6056c23980d3232206e431f828480c711cc0699191068a1cd418b863f0cbe06e44cb89cf1362261c1a682d70ef6162c4e680c10586009c031431788e60a16099846c837331cc1e5835512ed056e4dd897501c2273c4dd815b12e9034e2cd80d2826f16d42d1817a81a740ac09b80d31aba028425980ef02ce0e6c09c834b239a171485241678bc6273a09bc0d31aba40ac05084b3068a3dcc07280ef037204e418b834b02ce0f8c7e490a509263bfc2e29053239a16144cb89cf232e261a084c515136d03be24d84971371034e2cd80ef002640ac38680a109660d14069804d0a5a3c4a069c1331fe203bc81581330e1a034409b8013014212cc1a283e308ca102c2498f050842034c89e84490896118c2648f6f050a1dac2da872d02f618f41cb82b906320f6437f81930cae04221ecc933123e154449143978ac619ec04c82ed1346259c4cd85b712f10c0e28783d881df12cc0778003055103be099870d20560284259834506060e5c077844b07ce11bc3c98f4d08090e5e05084b3072e1e0a386d02b1ee6039416146ff8256068433b866d08d91b7e31b8e068817102c7e8840e85330a6433482908dbb349c69c81071b2d014e040805283770d147ba81ba84fb000c13e4167862a059c10646c7868a16cc098848907d610642e284210f3d193607380fa8b67025432640fb81fe03ec2d946578cee0bb404c901e8a5b121c225852c89f315842b4817a80c710e427c806320bd15fe25b865b08d913be16b82dd157511ae070815a813313bc04c446588ca112c235446587c6398420885b50b46114c236439b87c603ec09980ef1cc23f240208d410822004c21085b508ca124c8528a23089217141cd8aa70f3e126c24b8b1887cf15fc14241b981fe04cc0dc819107cd022e07f80fb0322022a1f5c345083e429c1f581310c9b026c0dc408b81f60d140dc80ef012a04c4244808a8c7707ac31d42838cb60a0c326464f80820cba0c4c1890a99193625f865b08da11cc8e684431f4d058604d8161042118ee1a2907e8c670c8c8a64027812a009a315d02f0b06196c2ec8f708b0708940a985670b05187e57e8af71e722afa04ec473013918762118e708bbf177c32b41ab9ba206ac6c34611841a084428b8ebc8bc726ec4c389750b6f0b4c36e409d887202722d9c1b9057b064415e44db929a090c48f423385a224820fac951132e264c4c684bb02de10a47348e70839b0bbc866407d80fa136c0e6823281a3005c00580ee803b007406881f481ab035411845979eee0a6a2b8c18702a5157e28a8b228a5714340a145138c5e0e4a013c09b004d0f0e882839c860b038408842bf893a1264507423b868e0d9c0f584db0d1602f40628ff107860afc04d823b08ba0cbc1cd804d060a18d42d9852a89ff16cc2d0817a89eb0b940af825909ea401a27bc2ed0c6e400a27ac0511e5e42540f680e5004d128e27484f48013002425144e38ade19ea26fc50b0c5a1e4422f44db8d1e3992082c5970e26041438644a3820a138a23ec1050edd117e082871c80130414004422d83da0e72067c6170b0a08b4067440788ea43221c1c33922a90dfe2688dae84b7097c14f416585ae43fa06cc1eb068a0d9c7fe902102ca073411b85f101ca37d412d848f01b10c767b9834104b20b9c799910105960f1414f91048607028482e42bd87d642e2159c34f0d9109ae1e69018848b1bb46f28f070caa3bbc7d9421b86ba1b4a100c2591e0d07162d78e7882af089410740cfa25e) (ReplayFast.packedGroup 6 0x7c00ec01d004e468220bc32506522a22106c34504190a361a284f4803b0fb400e427d851a09f21acc3590d750f4e1aa83d2881b0084052440b83d63ac2202c3610a6d0dce1938372831f0a7c0c743d381ee1372184c3670be109960d98308806f0ef401b419f833e135200ec3d3003a108c13280211f32254a1e9c01d04ca1084069842707a50fa61a7835112c10f4e010895d047e251a1d2c021127d0e8624d832900310e2e1948327142503a619480e886070b74191801884cb262c00e826508462622132c01d0842034c18182651315034e239856d20be0e2c1e980d30a42451a132cfdf04c90e368178fe1015616942448393082d0e2e239856d08321b5c83a4303803a09945548aff15f612ec0b787b50e9a145457b4265884e264a105c499092e2c92060c58b22d100261c6838b0011007600e80210182257c2fc893512aa0c0c4b040c1804246841328021041603041d084bb0d36250423580bb126d0e8601090b68183082c132849b0042030400e83a10e4e1cac6f2874d22d2131c25d894b0b2a26c21d0c23f006909960608021003a4612105c02101823f7c7d040c1803a03044cb81bf897626540b8869b131505c6010893a8183008474e8f9e813b43b4060809d0976131c3b186ed02e2277c34d8a0082e307541328af681832bf45878a05160a29ec25d81be813b281c0ea8b06803b027400e817106a212ec10580bb155a131c3b5872d0181082e010894f126a255416b8325041505c62fc8961013b007425f8021013a050c7d081b30bb21574887818722690276010801d069e0e8425d8fa1234e131c3b087630ed61eb437687430e9e1cb404e823f127224fc4a0863302e2430448043a1804217e400e823f12950b06395874d0991087616080e113ed06fe24c821c81331ba4279401d92a217e434584bf004e0e841d28363020235740a1801d235e117432f9035037e06cc2ae8099131106fe0df83e90036264a1f4c24116190e964bb89091316265c1a98f491ece126425d801b0b0a189c26389930ec21d8c3d687430e9e02744c6848313110e8625f873886e3023c49d40898112401a181c4bb0d350ac620a898284cb43f42d390bf14ed087604783a4837f29e400d8a7c8357023402b4171a0ce3d247b38a5f14c616143138482806b00d44a4404d8b4e24d200ec4b50692055c75682c3065e43941f4801c809305c40268049065d055e01f864e806b105449c4021804e0e0c01080c50042009c19c835b06ea07ac75482b10bd20d6c17891330896358c01a415383d6055a010c153004105861aa852282a7009c19c82f121990086013813b01da009c19c802122aa0d741ba82f5027605840c9815301f6478c0fa8d050356087411091cc8357257c4ab846b129905860139059004104ae6c3819f1ae50086247802103260e0c013410d8b8e4732069c0450741018e032841c8043009c19c90cd01a6009c19c848f0a1e018c7748f77004211cc8aa82f106e206fc202840b081a0692069c027067243340138339091e143c0318ee91eee00848aa812a804312fc04086c10886008406982f1021a1dfc024832f01f633fc0d48c5280c7009c19c90cd091e018c040847322ce444c013850f06724554178837104ca413427c81aa80c7143c031847308a504ae239833905e20dc423683030255018e013850f06724334013801f08a2114c07782f10cee04ac6368cef00c61084039816080c7018c05681b888a312fc360844308a1143e013801f091e24a424b850e87cf24bc48e8927126612641f3452386ae253a287c92f123a24cc281c5c7079d123e24780268a03273421389b08987070c0d48d8884df070c0da8d76841b40ac050820c84c317fc6e7418b8af2150c30285ec82bb09bc0ae415783160c7c130818d02ad12de24e83a4891f0ce40e34465946a02d44ee41bf8ca211920d3d12b0425034e06981bf034d11be234868288db19b42054047890e011a232c65b0cd21192234c3d308da0f6a205c5690ac2102c234446d808a357a232c4ff0d45118e272855a832b175c77a41939eae3c8c0c9819520f1114e64481a91b0d069e0d38c66841b083408682130a460832228cd8303523212225c48f0c460c7a205c4490c4641340bd4405802e019c23684530c4241321f7c0e1098609d4366876a87d7280c5818ff716150f9e213801a8397072c28a43d98c6e43ac280439b87a601141ed439792f2108c4bd4387870e0fba16dc6271fb50b5606f8b28858317e450e42ab87c610d420b42a98a061e2a119c4730465054e2d68f770a7a18bc0a983930aba183a142c2d70df50a0e1948327143d08ce21a856d055610120fac1f51375027e04f913908a1088e485899b224a259a0fac91912ea450c4e741bb86520c9c48b41b99216266c4b391431345059e4dd89b70036255a0b0c953134a006c4d0415b85a20b02013c027233503ee7df890f01ba25aa031c0632055039e0738233123d039e16d82d512c5034e63781a91af102f625982a88137084c108804d0321009e2fc802680c712cc05083e30815009e03189bb01a6018c4d880270a1a273421384c90ed61cb43b286e90136265c05e897506460b740708381224204441a78987049e03d44b086d507b102f628689cd096a0d148e7902f0e6a13fc1278247126625840af82f30f26158c111409b896a))) (q (q (ReplayFast.packedGroup 6 0x108418285ad0706184c2e291cd21020582182c277038e12ec24c84c50ec21d8c3d68ed107062614059890684ef071c1ae83830976126426087610f5a3b4425d89070b9e1b4c4b141c7803a02920b8c2e70c6e412c88581c9073a329a075c6271ec9009e31f83d90065007600e8f15038e009c23283dd01d60e9419289b1097600841cb84970416093454140eb804e0c140e3802108ca0fec1ee801d1ece06cc83386270c6a15741ac81d500920dbc393872b0e1e1d34075849709923fbc0b840eb86b22b7c5418acb04aa03ac13b815501b6293419783330306460a1fdc027038e11941ee8021082e46441cb84bb13610f761a8834d15cd0e5e00c82d712f50e3621484c886b70b8416e8a2c83ab0b740ea4359864a0c8c53041c7838e009c4c54305838e466a160cedd157d0ade3b1876b0dda1cb4860808305ae2b7a069ca0115fe29d457b84bb01a50a163b1876b0dda1cb404182d715ca29ac04380f083ab0b5c55b41c7803e009c4d8801d038e009c09d84bb00420d6c006828520020e940ea890c850b108436080c5089a11cc20e837b22ce0e6c2f284f883ab0cc426387630dda42fc4d341c78276071c00e85df02e212ec01381d4838f04ec00e80270bbe26c40a390010976131c0dfc7630dda06e64868edd12d106be76e82e91595059615b89e082470b4c18240278bf2009a01ac6c5128d009e00e8021004e00d42108427024614044a380c522d612ec192841d130617140b24123806a00740918171994a46b2091c027003a00d40b88325093245ac2478285072d017616b8982806b017401380210932007401a84650246252c4c38325069a0b5c160836e824712ec263876b0e5a15440918325035e0b5c83389628247419c49b409d864a0c8c49b4035804245ac01a894b139e261c2ca91dc806b461c24c84bb098e1d8c3b58de50e5a00d40d78f4705ae261202ec5fb004f008400e802700ba10842138501132612ec062916b027610744c1846d0b8a0d54863405d804e007404e805c816b0404091409d816a04ec24c8997132612ec2c784c70ec61d0c8b5897701920d542e28fe70c7e031420f898d07ba12341fd83890ba6262202ec09d004e126400e84bf0372050c0108499003a0cf489981bf08a2246402e89ba837f008424c84bb098e1d8c376846d0b4e092c47f41b98d16008449d894b067a12ec26387630dda11fc0dc89390c6e032435285c5091209020dccd5d02020d641138408813b06fc04e4027804200741b38027084605c40e38147027600340dc828f067a03b407d8ec919f207ec64c41c7891e26220dcc01d084612fc2478143028e06e20b8c021194a46a2013c465004e04ec0df8f6720ce189c0b884830e1e071a120c0c5083d071e4bb898d038e25920dfc13b132e04ec0df40b5804204ec49d402788ca008400e8367097e027405a8241097611440a1838d004d090625f81430932131c3b186ed0b4e051c1478240816b008424c80b514fa11444f1805d151d02d60108499097e12ec26387630dda050c24c814708fd0276010809d016a1204241c763099112063768de50b4e088e7a38916816b00740a380210902088c05a8a668903051c01084990976131c3b186ed08ff240476e893688cb45ac00e4453861a232a221c32914790ff6290852523cd0cce2ed90f48657474c4ca421d86c23a620e3c2d304aa0cac8b2405d81be12dc02b848108fe1bc437787450ea20ff41998456804f009c19e800d038e27dc076821d00ba27721c6c33d0042046c047800d004e071c4ba80fb01da24cc02ecec900b9088e0108222866716141c642038666165434385a7011e1bac37890ab0e361c2410143ef8dda0ba2120c905120e243c47f832b04aa0b4c0aa83ee80bb055464740278c6e40bc7f082f100ba06b42b7865b0cf500760138955004e0074120438d8c4e479a120c3a5048226b200ec38d027600721c6c01d20b2009c4d884bb03a90ade76e8a6083ab0e944d3890d01a7145471482e8804f007401381d5084e0adc06989cb045e04ec48a40d3856e009c00e80d320b2273c117827182762462069c2b703aa108c210802704e2034c4d14271866609c215bc1d5084e108c2108021127a034c4a342238276278a0eac01d004e04ec010801f09921d8c6f28189097607540c9c4c90ec61bb40c941d5929225040ea8900844324e434d89848327169c34d89168313273c7a3894a82eb152481d405d867a18dc7f090650da60bc418990d4804f007402e8483004e05d42108423235a266c25d8515071a1d8c376813b044505d600e805d090600840ba90671e9206cc2d280490bb206242ae910f22e6064a0c4c1b30cb6157415b81890de505d6221801d004e008426487630dda0cf4006822106ba3e34010845122aa1b4c26a819308ca05d46574221803a0cf4221849906ba3e341ab91cd067a455486686d3032615ec11080fb1a09110e00e802109921d8c376813b00990996317817a80bb120c3608483004e12fc26487630dda0084221805d093200342298cb908da006c228405d9e9201746f0826488a700342298cb889ab27f42d38a70891f10e40694483803a009c2398499027600840068cbb08a2114c1ab9175239a18fc2e290351df642ea236c9150b4e251a026c04d1205114e7cd890288a32464047894a8897252c12089cc804f) (ReplayFast.packedGroup 6 0x25dc4b2814d06a60da44a8414d81ee06f407cc63f1fc9036600d8e330276007400d808b014a0ce406c8fe501da03ec69486670b2e168435140d9893212e426287631bca1bb43b0871520b203647bf914f028a240c48388ff0c7e03dc169873681b325cc4b886c5120902766f286ed20d9022e841801a80f3045c22390bf00ae037c111402783e2087200dc2770036009c00e80790932027404580a5130e12e416b80190652419c4e7409d811613bc24c80a509720064191897480f309dc00d80270932007403c809d0682036405284b9098a1d8c6f2894b03121a2c80381f10336092449940d980f2252c11f8960813b0074013801b04ee01e424c80a5097213143b5872d013a25844a58249126609340bf9103139902761a7823f0702299a03cc499068a029425c84c50ec61d3c03c89bb012a24cc121824f12c203644e6409584b20b940af829120fa34ba03cc0a5093212e426287631bca03e41b081eb12ea0c8c04e89cf00f2097c04a89cd049e24cc31d829f081502562d68094813b451434c809d139903e60528499097213143b5872d12ea0fa41c0408b869a261a026c25906c601e40f6833f209a05c200dc01b004e126404581c71fde013407c9067038103e624c8fef0ec637941e5863f01f208fc7a38249029a10148338930829b419c4af40f984b20d0424c8351239a17141e5863f05ce0d8c0198e6301f203f40b08935080a1ccc0f782931e66442c0a6827c82c3096412182bd1235013624c8fef0ec61bb41e58649009a24e42d38906809b12647f787630dda0f2c31f8161047e169c0268249080a23fa0b0c4991fde1d8c0b08900840b18dc17191ce8167095c22f408b8036009c1a88499003a022c10280a507963fbc8e686490ec217143d690651c6e02ca102c08b0d16006c0139065040a08a414683e70486093c4ae420589323fbc3b186ed0d16081427b822101b6028c47f42058486093c1708385045227a2045c4bb004e126400e808b040a02941e58649130a110c4c14213865228f41584205804e022c00d84990bf608144e5814f084e0cca102cfef0ec637941e5863f06a212ec109409b845a00ca045c01b004e0d4425d8499003a02941e58fef0c921d8c6f2809b130a0ca48c48699011600620a9cde50652462434c80190c4e1614167849123aa274a04dc0a509320f2c32286410bde054c122809b01b2257a04dc2591fde1d8c6f28351239a17141e5863f067e12ec19491890032189c16782e1013634bc165910b05260814184891c848b096424c8fef0ec637941e5863f06a212ec121821312620a34173904b208a1a3c2b8421384b20cfc19491890d3200643138585059e026c1498703040a401a0a9c25909323fbc3b183510976084c0a9814f12bd054e24c8fef0ec60d4425d832900320b3c170815284270964376833f0486084c48b893105ce378c0af909a8427379419491890d3200643138585059e34bc8ea88fe81370cfc19491890d3200643138585059e3ccc165821301360c543d1806f194d054e6f2833f03ee126419491890d32091412886270b1216443858d2f102a11f204ec5850129006e013835106da126400e84bf02a60bbc05283cb239a19242e28963013a14ac4b884270036093c4a68e15123d02761a891cd0b8a0f2c31f84bb126e027411f8019129a0924167861b123d0bbe1a884bb09320c0a0a9c027093200747f7876b0e5a15440a9897309323fbc3b5872d0aa21d8c6f283cb0c7e0d4425d84bf01820ca434b80190c4e0b3c170867d0cf628c42b9847682a7009c24c8061803a3fbc3b5872d0aa20d4425d84bf06960ca400c82e1123e15bc074915f00c1009e0138153132d0b8e80382e70afa3904818419b84b20b940cd839d1d650af60cd86a70586435a0a9c27702a6007401380a51612126426287631bca0cac8338499098a1d8c6f2832b0e9e25947b3898d0c4e4572107c93b0b4e24220a9c01d004e0294584827702a6083a118c63b0a22102a107c4991326109c26087610ec61eb46f28ed102de25dc4a8814f04760c5a0a9c01d014a143424c899502a6259406c895106ae31cc31f864912ee0b9c12c8363194e425407e80f9073a0b0c15e4153804a263204ac1eb06c60d147058703012a054c18f8231017e083a13bc0272335088631b83fe804f009c09d8499003a0884052422388aa0bfc7d7422192323fb43b186ed1dba086c4ba40278276009a0e0c7610ec61eb46f28ed112723d1c4c241678c921182059c98302de253a013c0b3038e009c24c84bb098a1d8c0b38499097613143b087ad1da245cc48341678dda169c0b0c9410e9e1bb424c844701be015c37183f108a902ce01384bb093213143b18de502c202cc111890081671bb405985a7129105860e38499097613143b087ad1da2009c24c84c50ec61bb4110819308fe24040e08948804f071c24c8161060a009c21389151fda1d843b187ad0dda3b4476e898312e210c41ee4027838e058418284bb093213043b087ad1da2009c0f59173120e173c4b185fd05de4472013c4bb09821d843d68ed10ec61bb419c83a504ee173c1ee801b129a0b8c12c816705f2009c3584167a17e059a1eec68b06720d744ae897122ea0b8c803863f0f460a3c31b80330cf601bc7c343a59306006c4a743338036257a13bc9150036240a0b0c49904ee)) (q (ReplayFast.packedGroup 6 0x9457b4165893645a20a9d1910111034e8418032813b02744f780e11419027606e80df1595018682c8033801226c4019801d014a00244bd803b89760d54324815308f631ca019c06100661a2c04e84b5069200ec026820480770184019803b001202740e380d302ca469c1a88089239a1dac2e3872d0aa2093454a823b14c105961a884bb159e0c8c16e820b0031034e004898a813b027401d803300120d8c0b2834304b20b9c02680d320020f6429483ca82cb0024800814f837e022204ec03b00660184004801d16562be415f8a0f06a21b241238acd155e3fc41a1825905ce0f6201dc13b003a002403080330076027480089ad01121d843b187ad0dda3b440b789fb153e3b740a38ab6813b2cac09d8ae106aa0cf425d82bf141e2c8c28a91cd0ec6171c3768aaf05d244cc88f8a848077071c019806102760cf43458009200202243b186ed0076013431b82e31fc100ee80081b8806746440048061003a029404487610ec61eb46f28ed1013a059c019898315ca059456d4033801202243b5872d0ec637943b087ad006605bc01d8afd15620f2c12785510c7e29442028ad08077002404487610f5a1d8c6f2876b0e5a00cc0b7803b02ca29d4554814f0012187a019c4bb15f62cc41a88329079600648c485510c7e0b3c3138033159d059e09d809d803a002403080a501121d843d68ed10ec63794376816702e2027456d816515c505c65098afd21822c9a04ecde50dda06240b7803b02ca28040b88aa914ea0964114833f000602720c4cafb14220e2c29d818923122b3c54381758c4e006a0b3c01d0012018405280890ec21eb476887631bca1bb40b389fb15ca2b8c32a872f1f6605bc0468a6b0b0a388454f41678012018400e80a5135e002404487631bca1d843d689ad02de00ec0ba833702be27840a789e682cb0d448b485f5239901868d3806082a73b4407b816680c305940a9806120ce064c1a884bb00123d9c0d9850d0aba0d6400c8397059e0d6c0c38e088327419c00e80a501121d8c3a7801d001202947b3813b15ee189c8ae8abe80c301840b2c009136101860b281530012007403080a501121d8c6f289af079618fc1a884bb00120ca48c480190c4e0b3c1cb803386820db41b182590066006c799910b05260e7413e81f1234105960a980090276262a0a9d00102ca002400e81530326283c50a808906a20f2c3b586490e5a27ec1c089ef0137419404d4193803a00240b28153032602243b186ed1bc60b543b186ed1bc6036c76e90c11596088415b4193965e12ec1a886c9159a419404d8b23056e14520a9c38b02a6283c50a8a13097202241a883cb01e21d8c00c86490b0a379417082dd13f61a5c4eb89ef0c4e3d8c7ed89e7047e27820a9c38b032602243b1876b0dda379439691b721823b74837815316662b4c5739169035207fc5454153871602243b5872d20de1d8c3768edd2182379425c8351070a0f2c8e682e10c8219140cd81af15ca054c14241af9bca0d448e6819b035206bc5448a51047e3d8c55841af86a2473407881890d2e15dc43384de83530cfc0af8b268337221c56880f10d2e15dc26f4193965e2cb425d81cb164506267f7808781e21d8c376808682cb400400481650436262a059c68906ae45d439086410c8a02ca0b2c16501121d8c0bac6ed001206e20b8c2c114010596004801d165e2be400e8009141e12ec0b28edd04362b320b2c6ed0ec6157a0b0c1af02c9057e1738200825f03dc6fd411386ba030a087c0dd2261030607b86491bf5026e1a186371fc20b9c12c85a50b3243540e484e280f3072433d4035a10a048a00dc33f06c60b9c12c8f3322160a4c826904b04fa072404d4009803638cc00d8009006a3f7c1b68f9e806b126400e80350e561d3404480a4806b007400d8009006a3f7c8bb849906d2029425c84c50ec6379403c895f1fbe02948bb84b9093213143b18de5019a01e61b4868d0932084c060807901162acc1ca8a98819b091c4e5408b8d1a196414682a3074e05d435b407980f2084a044c4b9098901e61a78243048e0e04497828d12e100d62fd8009801200740458035014a01e48338499019a029203cc499097213143b186ed041d00d6045800900361a3424c8337038e12e426287610ec61d54376874f006a45dc7378fe50c7e036403c8e9301ea03dc1568089120d036648785a7128100d609d801b038e12e482c8499098a1d8c6f286ed08da109c0c98901006a2522045c00900360074045813b014a45dc24c80cd897213143b18de50655022e0048499003a029400684b9098a1d843b186ed0e9e11fc2d380ed01f6243c5d38c99174a111c7d7845480b306d46b940098036126400e808b01b204bc0af80a512ee12e407b84c50ec21d8c3b2876b0e2a1d3c6f286e91fbe264c8bb89950b163d4434a82f905f60bf431380090802248c16c811303520a9a004c6870eaa03dc25c87db0932036c087898d088e13c4749862908aa121406680590c960f7c1f0800882bf022c06c812f2335053619f868d1fc23ddc2d08530825f04ec00d835f0186007400d90590932029425c84c50eca1ba43b18de50ec21c5419f814d01ee07347f2815f0c7e0b64097811303620bc452a8d9c82bf24c449786c511fd053648389850d8a260a06cc08b0036126400e80d9014a12e426287610e2a) (ReplayFast.packedGroup 6 0x16ea02dcce1197637646c382a1010a016c29f80b102f9027e1b387351ee60a7c882837a813313a42728662810f32a40bd4061886a3302007d1e100c10016007894d0436003c00289508077061c0bc400f801e001401d804d120a00247748973081a12e4035c1cb12d500ee01d800f000a013449b91e312ca241407c801f004602944b98fed0ec61bb46f284e0809b04ec4b2403b801e00144b2803b027625d48f1850312e100ee002800f12ca00ec19c835d06ea1a1401981c50b5e10d4859814f013e185c33683931dfe19cc0d3826319820644035837680770014007896500764784019403b800a003c4b2803b05ea04ec02680868077003c0028965027600cc21a803b0ade18542e28d47079e07d2045c1dd0a0a45e201dc00f000a259409d8033011600ec043408b816e0aaa043c9d1146a28cc25d81cb145d013611e8936807700ec20980810ada0ad201dc1a11cfe3192010c46721b5003e10d800f000a12fc0a1836b0d1a12fc02680210116066400483411ee60f8c25980a12056124c07290370586113c1bb84e90c62423c2df8fc91cae11dc20882070526317c1798922801f003c002803b0156002201dc03b010e02641ab8009233e041204cc03b010e0d5c4ca899309360432043c997007704ec1388357001200ec02bd1e306ae043448a403b9a8e0412007c033000a00ec02b80870132029424e8fed0ec61bb400783310242037c4dd400f80ae3fb43b186ed0d16252c4dd81ab001d026607880a4810f021c05583570976127408d80a5239a45d426285c70c921d8c37683eb066e1d3c37680991fee057c5744099966a2a4457680df01d6006a043c0ab0131015e010844b004212741ab8057239a171c4a3405786ae12ec24e84c5239a1d8c2e386ed05d226da01dc03b010e02cc0528149019610d424e8a931fda16bc3b186ed0e9e2cdc22380df00ae1154046838682930d5c24e8105a39a171415540b38076029405980f1939e032e10b89ba816700ec04cc0a501320d5c34481e90662127408b8fed239a45d407887610ec61dac2e486490b261c6c37681490166032c0904099814a3fb43b183ef1371021e00280870042252c11980bb132e261c4d289bb06ba0cdc17480df1f1a1bbc04c8932810f12ec010803b07da02ec0438949020a072c5364105866a0d5c25d86890bde127408b91cd22ea131407885c90b96190c3b18de502921a5c2858104810f10d401d84bb0466064c198849d010e13120c9c0bb132a0d7419b82f11f1a41cc4c28081134608d4498404d9fbe3e7a01dc34320ad00160028009007601344a686df049a24d20bac72b0e9a03a628a8956809b091c002403b800a00ec24d8247129a093449a840d035202244a787630d5e006a01dc005048e257a002c00506da00ec07489cb12e201347cf40e980120db425f80e921060fa40048973139e02ec05280ef01121d8421a83e3097205963d68fa70d6500ee002803b139605d44b8403b82ca261401d8fdf139d00ee25d803b081a461c837872b0e9a14544dc417586da002436f8f9e82cb00241b684bf01d3153c0a140ab896202aa002c00501d2257424d89710176029404487631bca3e840ba918881d30024002849b097e420c0b2896107d2253425d82e701760294044876318e60e846f2863f05c2462448e86270ade03a41c7867e82cb0014841800909360d3c0b28975047e24dc2d791cd09b617142b790f882cb0d3c841800909360db405d80a501121d8c6f2823f2312189c00d8a21129615bc0d74005800a260c002836d035210347cf40059fbe066c0c9800505c205944a741af886a03a20b2c49b035e02243b18de5047e05948c489211272161416d41af881a08fc49c400580120fb4552819b06521dec1b787250e4e1cac3d68de50e9a46244c384bb000a1454550419b9fbe066a0d4c4b9069a0ca424d82d70031066e0cd832909360b5c37d89608337064c1a6849b00120b5c20a83ed0ef6127c392872b0f5a1d3400282d7069a066c48c82091375066e24d84150e561d3404480a500123dcc39a84c908420f8c1618418800b142c24d84bb0d66472c26385150c3218b43c78713047e00120c9c96303260b5c19491210e561d3424d8089081a066c54d84bb0a2a2a5a0cdc23f14ce12ec28a8a6283273f7c4b841898dda449a0b8c0c10eae43ca0a9c3891a31030625e80c0806b0f4c07b8034803b037408880d3003a1b92061c15302f501261a484b51e96012202fcf77068e179c061805f062605c473682650d4505c624385a109fe1a742cb862482cf0d0c21f416183d2080a0a9c36102fe0bb40e4914a829f159c2d48616828b09ec7338616825f177428441138ace05ea087c2df01a7043c76e4009822600248338144803b11ec3674009801226bc00480d3003a0294097897b093602243b5872d082a262a0a2d19b025f00cc089835f0da5044e01980f922ee007405284b901a60024089812f156e2b4455f849b06520622097c0a512f6059c319872b0e9a054a089c13b01f3034c0198009003a044c05280f902e1044e0a780330012034c00e9001028a18fc05284b901121d843b187550dda04bc0898160825f27ec0978a0c829f002400e80a5208e053a0b8c4b902e22adc4f78abf093a0c9c0c4c1d50e7905c60ac89fb140203dc31987190eb5059e57c8afd157e)))) (q (q (ReplayFast.packedGroup 6 0x12ec00880190012015c03fc0090032008c0fa4057921e00642aa8916802312742de84c48013002402683e3000a0264008404da33600660118033000a106c026800506ce0064010802312ea25c44b58351092e47342e280c5049a38d449b404d80320084026404f86ce0e740c68c9f04b60b3200cc05706460b740118033000a006425d90ff0b8a03148524019804602cc00c8005004600cc010916b009d006602b832305ba008c05284b90156125c23580e10a2a01fc00c87630eca189c180870f0dd20d3413a8111022a03d40da8933139e008c019800509d602242cf85b103921b52044c023130d015e09d80d9132a008c019854f00ad013e1b383490d1612cc1f180bd1fe202648728493009e03fc0e98d65012e1124829851f03e5015e02b80bf097600144bb898d01aa145202bc08900ae0012044c0bf030a25dc0108023006600144c6807f0c4e26542c38993009213ac49d85b10b3e092c0e4892302fe022417680c302ae078206ac7650dd242f409140bf804604ec4cb408985da14441e18f5e80af45ac052400f81420292002c08900ae12ec007800512063dfc376876301d1022609d80570976003c002895102ea154202bc00f00462582007c023006602241ab84bb000a0f8c02b8435017e04ec00780d51efe059437540d5922e11ac48740bfa336008c01980570a9e02241ab84bb000a0394077830280af022425d8005017e04ec02b8f7f0dd61bb43d6876302de042205fc08906ae12ec00280bf092e0c0c2818992817f26dc123898c81130014044846b0157008c4dd407f81c201fa044c0ab017e008c0198005139e24648f1868b09620cf47bf80dd0dde1d441f18493011226ea05fc13b0157001405f80ab004624641598996817f02fc0118033000a273c4cb80a50d160d3c1c080bd0e56153c4d2874d071a273205fc0050972008c4cb89bb069e125c18140ab8046127405540b3939e11ac4dd4089888a115c31386a48047008c00285eb0011008e01180be80ff125c2e684470aa5008e7ef807f001217ac0118f9e80ff3f7c04480d5081a01fc25c89b7035202cc4be89570462093c4944089a2ee103425c80d50646099c077800905ba00641a7808912bd03562fc80d481cb265406cc46b131902261b5868d068a40ac0f58e4b0111035601180a522ee265403f898c819709344a040bfa336008e71980bf0046002205fc005017e007c09d80a502b2009448740bf800a007c09d80a502b2245a03cc2ed00f102e6175845322a902de8e88ef481533d648418199053a159c73b80a90ba23f942a382f502a2434c0f18505016e09ac34086830a4e0a6a05bc6130c2e174408940b385ba0d3c1d040ab892e2872050c233091d02662f4824080fb0d8403e4089857203b2042d1e107fa0e6203fc3bf0b9901de047893880eb11444d8405b81b2269a02cd109065d00860048267000a106c0104051876636f2010c267000a38cc1338005004201641b384bf00a1016612c836706820c7439981ee80a30b9c078402f8ce20a5a010c267000a01dc04f80a51ee6008417980ab010a01d401786770dc204ac03f8058805f02ac01082f300ee099c002809f014a021403a8f7306ce00bc867805b00a2089c096408583d60832017c02100ee00bc1338005220a027c0528f7305e602ac04483d5013201d402d8b15000e01a4042866f025502160db808480eb12e435a80750989026621084c900ea016c26b8069034902260108267000a01dc04f802f1ee612cc17984bf085a05b47a980990cf245fc23b40859bba370c22d8d3c80eb1d843d680ca805f099c00282f301560d9c33a828b051240ac03a802e80ef0084178919a80b709bc8584051898631b2017cdd11ba635cc0fe85ff036e2892010c267000a12fc01084d9005e07ac80b8e00805f00840558267000a12fc0178341013e12cc7b9805100b615cc2b1856b08ee3bfc33e866304ba128c8be829480b700841338005005e3dcc02882cb053e44140008181013e12fc341847700ee078a028c267000a0084017809f09660d041b386390c6201442b98563002605ec0f983e5206d014631886390156099c0028021005e3dcc1a0836700a202e405f8133078a119c1e883910e660c7c0f980850b7608ac1138ef50752016c6e88dd31b7e37541548d8680b7199c2a640518c62099c002809f00a21a04331906121e90146133800506ce02ac03a86310c7212cc04f84bf08ee01440ee81e503060f341e384ca80a312fc1338005013e11dc1b380ab0c6218e41a0800304fe07cc05b83cd0b7d00be1338005004213648cd402184ce00141b380f906823dcc01081eb014240ac810827d01ca08440c78136804303e47b98267000a027c1a080ab06ce008401780510cf6040c88e405181321af418c825d20c208da017c267000a00841b386390c62014433286711fe208642c080b3005e087c2a2805a80430d0405c80bf078a0082028c267000a18e40b68ff1027602941a08267000a0d9c07a81330b0241ac02880d501b60222081c319061e468c35e40f984ce00141b384bf01e317dc0a1408992461ad404487650dd2462c08840eb82c6421a02cc059191103562528b15020601bc63240cb92423b4449940b7830615940f140b386320352058c3db0736433a042c0bf01720d9c0f281e3044e058c21e407580ea) (q (ReplayFast.packedGroup 6 0x1564560405d84aa017435680a3160e1ecc580405d84aa0174077838901c2345c67e82a519cd03be50e87b3142d028e35680dd022a1b9c376870f023a028c07781fb1505043e48586ad15e22aac11f8a7e821b10ec01140f981f203fe3178635072503e63038f4923ce1d040a140f589a2033c7ac836d025e407a067c2af1c66254a05cc6031bb501561a88054816704f44854037934a25e44cd890b06aa082200fc13b000b050c06780b9006e02cc00280bf003e026400e80d9016a051c06a85c702e2030a00fc35d01b2053400f914f00120294055833501ee0b6436d80c2800b033c1338004819f02e406c8037016617bc011814306ba1b4c34280bf01f209547a280c2818b18642bb864709bd02e60a18383006d02a68b98142806f00dc0548005006e02f400e824d019102a610d8142806f050c059835d006e18fc05482eb018a02fc067856f017219ec05286270cc2030a067c0bf05d602f405580f9019e45cc00440cf8952055488d8253058e03d408740c585d60d740a3809b066e02ec0918e63194e00247c680a5216a01bc0cb84a90dde152c3a886271eca030a054c037017a02a404c80d90c9202d201bc0bd0152026406885ef0166033c06a8147017e00dc08680d909520d5412a82d30aae02ac17a8189022500de0a380bf01ba02f408b82eb1ec645cc05580f90012055407f84a9223633b46aa830706021e6432e8653040600dc0d180c4819f0d7405e80a901321a240598331022e07a41ab812105ea15bc14786d3001202fc0b084a9224e031437586f504d21eac06c8435019d048609080bc8247037c06140a99eb2050c06a80a9024308f405541138f621c5c0b94023803a0434004814301923d9c31380d920ce143405f8023018603841bc906e81a312f405a40598a9e034402c411183b607740ab85f2821b002410d801d23c20cf406c80c5027602fc1ae80b304aa0b4c06e832d094e46e4377871104f2189c29e80bd0aae3e3405540838ce21832028c28100a2020c63f40ff833a07dc0b58e7f1d76170c0b480ff03fe3242084c4ab1e2503fe6cd81b70386354c0218c74816b0214052403592e2037401a409f8ade0202029c16b00a5021605a80c9010a002404f80bf072a030a05ac085001204ec059809f017e450c0614085816a027c0a180bf0166037400280ed0142478406280c3012e02140a940b588b204ec07f8ff101aa032412380210a1a02d207fc09f017e03d406180e1027603242fc809906a20b741c090e10e51039612380d4813f039404f80c9003a03fc12680bc813f3f7c04f40ff813e3f7c04f801f0286027c1b4813b0192044406a40e5803e027e10d81090286032404f80c522d6036416b80e51fe203fc08681130b6602f402a906700110156192805506dd044e062834102620cbc24a800906520dbc3938de50d323d1c2c28e0b01790436093844d078904260a190670212002406184a1019202ec06c82d7093e189c06a823f017a100408241098192035408480b320ce036c004810d0223091c00e410d8186128419480bb01b210543938de50d32161416b849f0c4e1ca437480a1012e14d411f80ab1fb602f2084c0bb01b2032416b83e90412030a082c0c901aa090c05540e385ca0a1a066c4710745020e1d88c8680a30ef4028405d942a283c506817113f5015e254835101060dcc39386271bca015c341403592e2038450c401d819a0414066805d139602d409f8993064e26dc00e89cd088e12b41cf8971006a0b744c186db01c603d43138f2d0d4a3e7c37e830d22ad0076066805d139602d409f899306d61ae40b391770c7e25c448a908313060b5c07b801c816b029405a85f9139902d608680cd014a01744e584ad08e215fc4db80cd027a245409f899306a201744e5839f12e21a2405289471f3e1bf408480b513050436066813f132626dc09e8915014a01744e5810113060b5c1a6839f0bf225c44e686a904aa1a2431382390219034e1a88a0a803b007423c80d280bb033402e8105827a245202ec1051326017439386ed218226da02ec105132601744e6908305610176082899306520d441b7805d020a264c194835106de0b3c066838105c225c4497813d0176245405284bd022218fc35887b10f5a413c28c8946822309641b18e63080a061c7cf803b209601aa086cf2d128d042616882550471041609f80cc80770b9412c8363067e006c826904b0c62072401d848a820712ac66040f9817e0b7c05540f18636000c14840ef84aa03748a440af8b1602ba074c30d2141001600281e681cb001457540d9800a260206ac00512b5033600289c4819300144c840c5800a26aa061c005136902fe002896e817b00144a240b3800a244a055c0051259026600289c8812f00144cf4089847e279203fc0c5081500e61a8803880d71a3c348817a80af29548949068809b462c16c8976806f052c0fe81ff194100ce28e81d70ae900c60188507006d008e0028a64804300144c88945047e256a00cc00512de46044e34011819a257a004c9c7000b008400c800500fe12ec004806a800b006403f804d000a031400880a522d6008c01983e3093a12ec26287630dda002485284190b8a10848e680c905f242fc55c4011804600cc004800512e611640084019801200644824011867a12c434583e31fe2035c352400980fe) (ReplayFast.packedGroup 6 0x566c980811b7e005468f81071a6e3a0402280631b4900566df808100823c143618f25002a01a46d28cdd1dd6360465a8d93000202642688dc31b76075c1fa819f1acd02666df8001009e13b2031c00109a236ec0278dc303ae074404c89a700320fcc1fa801d1b8a32d430280631de9026600084d11b76013c6e18d93000602640a0890d01be347c04dced71e0902664c582d705ba19ac338897b039e25a203bc077120d023e4d78917011e252204bc43b0001025609e80008127024c04a8dc10056372a04ac04f006236e2049cdb11b4600ec6d4406f80de36aa01bc0371b7d022e6d38c83006e36da044c02d07f207e2043cc5500763142017c677005d0216042802b009231ea042cc8100263692041c0df01821d64092407d9436037403ccad701be27d2039ccb71b52000c063405d991201740268dd080df321401b8dba80db180405c405d9b7613446df405988ea3fca029c26d1a4900fe01f804301d1014609f800080270ee4009404f876e004a026c3b5002501261d9801280770ec40094037875e004a018c3ad002500ae1d58012804f0ef40094025862203c2010c39f0001007e0848000803712ac0004019884a004a00bc5211d1100261ed8051002500168d8801280070e240094001803e03240008017000a006406183410176029400186270c6e002425083290d2e008408287a70ea20252001c01f0002005c00c801b0041000600b801905ce0964002834106c21ccc0f7910b002e00641738005068209641498003004e000407e85d48033001400c813b1fbe032400e824d017a0da40724019803e026406c80190e4a1eb476880b48033006400480c9082a036200cc00520ce005e00f80c9017e030c00b801d072a002c0044017803e032405f82dd0646009404c835106de009404c80d1003e03241a8802b0e4a1c9c3d68de50d66005c00c85c501aa02140944025804a17e40524025817e030c015802500be0022015c01f019202fc19182dd006202641a8802b06de1ca437480c301c201b2018c02b017a007c064824d1eb20072015c01f0041005e0688f348027004c4c4813f012d004e00980171c35004e04b8013210625e4015890b064e00c423880a5001a266a018c09700261c144d0402b8026025c257801d01ea3f4a00bc0131eb2033a009c9a5002624f400b80970056242c11789990e0e01ba00bc0171345008e17280928027005c4d18013072a266a009c967002600ac05d86ab12f20b5c01b401392ce025c05284bd0166005c4d180130fc6008c4bc82290076254c1218924802f025c00b800b1dd237c2015c13d012d008e16b8351065214e4104802d06e6034c06290fe802f04f44858351002e1bdc16e82091621005e1cf8966801b03dc16b86da80171a4c2f78017004612b4006800b006200aa005c6930bde005c011839f0016003417b856f0092013a018c6751fa5003600686930bde005c086400d8016142401886930bde005c0118ef3073e013c23a8081027e04f402e800d00a6039c026892280a703b407d8058801b1a4c2f78017004604f47798031001a013c02e8475073e03b40398053095a04fc005855d0ce219ac0d686a504c60c3c1848a2080e71a4c2f780170046002c04187408063002c2d580310c19017634985ef002e008c23a800b073209ec62d8740809f1a4c2f780170e3e008a024c4d10c29005e02484ad002e16942cc81c90b5a16ac04d800b027a0d8c076800d009e15b4305855d0ade399c26981ad00a619c433b8263229613f4352903b061e0c22027c017009204fc2d6805d05da288402e82ed0092005c2d585ad027a003404d80ed0b4a16640e4800b0c2a11047c88053009e134433c404f802e16942cc81c900161a2c317869f035a01f40f8804e80bb012400b85ad027a026c2d2859903921a0433d847508e218bc0d6805d030e022a037c23f12a50176052867b0c4e03b404080fb18b2017448589670cc2266a02ec07300b901660068c91189a342c68383bb1f5101268b98143002e16b402480bd0156092406440498136005c2d680590366012417681870221017647f89290cc2247a00bcf4922e6005c0a140318aba159c00580a720ae18bc1878086802f3f64005c6930bde002c01180170aba06cc0544017802e1a4c2f7800b004645cc2d685ab0062026c07c814300ba117425a8349009201640d9842b0a92044487383d680bb1a4c2f7800b004645cc2d28599039211dc0a184b5069206cc215854902020b22018c6930bde002c01180170b4a16640e485130cf1005e07c8616801712b47e9800b0c0a19c43a0400b88ea3bcc1cf85ef01fe029c7b3874101da002c0b580170a5e3ea40068081188e325c64787af1925005e005847501fe029c3a0827b01f20204056400b8bc203fc3a085a50b3201e425686a5061611d4053827b073e3d9c07680f9019a3bcc02e80ad0a5e3afc01885491c76005c005806f06ed00c6056819d03be022c8bc866f094a02246748ce719d600c4672408998a23124625876718ad017607f87410b4a166403c84ad0d4a0c8423a80a704f60e7c7b380ed005603e40668ef30b8a01c4079808b059e19bc2e0839304c6423c087805d01122b7435689f88113028c044890081471ab4536823f1541017602e80a301de27dc4f8817113e503be3568a63047e2a5a051cac313d6))) (q (q (ReplayFast.packedGroup 6 0x2532007c9b90017000400e803b0082003c86086f50f561b643768727049a0df4127800b1291003e04a8001003a00ec02089170db21eac39681bb049e0934837824711fe2404483807f1205003600080070076010400c8003001a0344072400d80760022005c011130a01fc4984005812a243a000c033000e025c000800b0ade00b40a28004801300240038e67099e1a0a000c00b01020002004c007001a003c00480d9008a01ec0338012801f001c0068015001e009a00ac007001a108402e400d802a001c05f800c802b001c7808c888027004c0148081033a005c0eb81d103b200bc782806500360054012401b9e0a01946dd8dab1ad2360c66f8a8103ee07ec00d8cb8802b00546d28d7f1bf2336a00ac02b1ace360400a8cdd07da067c7658cb4805f00a4040801703b2004c01a86dd004a041c68f802b1a3100966c9802b1b21005e0178013805200dc01c80130102076400b80310049004e01b80131b9200f400c40398052011403d8069010200e41e481dc807b021c01440398052021c7284037805202d408f4029800e00a46448dd1009a36fa014c029006d00d60038d3a8053024419d401b824e02da009c0130036047c000401b8002025c2df80651e4a01140144001812e00d401c801b05560f8c302840f1936000201cc039012e018a01cce67006b025c00380088067001c063402d810215bc003811f01b1007e05486a08027002c003809701b2027c009400f808a3c94064811e801b01c40038e67006d002e812800b06c6003c06780c505da0aec006400f8ada001c21c80c708d100362b68007087202c409c400b8142003400580070872029400780a7016612540288977132e2654484898d066a020a007c09500160294006856d000e10e4063800f059e11ba007c00f130e246414185591375003e0078917130a26e41938558801f12f41948039003e034a006c00d000e10e4053400d801601440168917132a26144dc8327001a003a016c035000e10e40598051001600b44cb8919130e26ec141800d02b602944ba902f00de011c112402d800e10e40598495018e00f40168907121e437c007402d86a200b44be80df041240fc1678032805b14ec1a88041011a001c21c82d7093e08242178057005a0224313896b01b616141fb80c5067e08546d58771053100f602889771212263419a90bf0dd61d54060800e806b002c01d804100a2023c03a8077006a0d5416b8055120208244a0403b800e02fa01ac371121100ce31380ce804f36fc06e8dae800f001c33b80270172028c01740278146001c05c8677004e00ec018c0170c2d009e01380a30172001c33b803a804f009c05180070cee02e400b802e804f028c0038677004b01b400e401f9232192448340078146001c013802501e6018400f83c1019a062a00fc025000e009c079851700c2150c035857900b20214335867106ca3f0409b8263003e0b0c0bb402f809e00c2014cef50109001e05c80270146018c01480950146001c05c80810ade026c03e40298146009601380b90062009c05c80a3009d001e05680a3004e02e405d8095026604d402480811d0206542ce809b0086001c01280790ce219ac0e8856f058a0064186803f007a014c06a8033006a01cc04e4025817202ec024859d1d02010c04a809b010204d405680a3004e008401780eb09f600940bc80e301ae18c40c3802901264314304404981460124013c0b90146012c08f8e67234a1b0c013809501f5012e05180b9009600ec043c0450115014e0298272809702e471f804b0d7e0334030818b017901f600c86dc80f303ec0734035806a01e42c68fac80f301e413380e100f9012605c8062804f021c0138d1d0092348a013c08701de009c68d404f81ea00ac0278dc2806336ac0188dcc81cf03c4073403b81ee03a401d8049191503de6e68dbb009a321201dc03b01d103d66d58da5007636ca018c0311b7503ce00d80b5198100f604081d103ae07640ce8d1b198633fc6b48d090a8204643808e4d0792344401e8d21199a19c469240f181e200ec0278d0e81e334740158d14810f021c62940ef809a00ec62940e99b86009c640402d86a200b2019c6a5006500de6d780371911039e0738d228067118c27380330c21039e68d80311a2103960018da681173c9406440138116004c63c802b18fd004e045804900263682029c15d00a503760188dd081b303646d38da1007636b206cc0d91b6e00c46e340d98056013c6de40018206000202ec05d00010356795800081a30dfc00040cf880e0002066c707000103262dc8000818f3fcc00040c58a360002061c437000102fe7f58000817b3f5c00040bb88e2000205cc475000102d621980008167134c00040ad899a0002055c4af000102a6256800080db01b41308dcc80c314cc000405980020164255860500c2326c7eb40a7800212bc26940a389a2000200cc019008102663688000810b3914000406f8872100a00cc0190039018e042806e8083018c4bd8041210626c2020c001027e0104051898b06a20262051c98b05ba00844b44041800204fc4c5806312f604f448689af0a7625a402082e1124e008c49f824d003a3d8c8c9404186a2010204cc13d00822432031c001027e262c09e890d05ae0d34020c209134d00566c980151902042c0008dbf1a3e134436180851b75) (ReplayFast.packedGroup 2 0x1044b5801113760d4437b800480230004007801d0196017c005400f801602a401d8041000e030c00f80031b5d002e00580050002007401d8041001e1b643d5872d0f521b2c005811b06fa449c008897d00b6093c01189288023000400e803b0082003c36c87ab0e5a09341be824f048e24dc4b1891f00fe)) (q (ReplayFast.packedGroup 1 0x448480ab01320032000c001007601040288005131a007408d80df015e26540548021013200ec0038041000603b40048d12800b00ec0058021001e) (ReplayFast.packedGroup 0 0x288005131a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24865 : (runProg 6 (evenMask 217) (s24865,get4 s24865 0) p24865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h79 h80 h99 h103 h106 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4032 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨Z1962,(R (R Z6568 u64 64) u128 128),Z1962,Z1962⟩,(R u24 Z2856 24)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4426,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1344,Z5469,Z1344,Z1344⟩,⟨(R u45 Z2303 45),(R (R (R Z6855 u64 64) u99 99) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u79 Z557 79),(R (R Z4753 u8 8) u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1473 29),(R Z5732 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,(R Z7220 u44 44),Z2522,Z2522⟩,Z3500⟩,⟨⟨Z968,(R (R Z4844 u8 8) u72 72),Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),(R (R (R Z7604 u64 64) u99 99) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4139,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1155 24),Z5316,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2030,(R Z6632 u44 44),Z2030,Z2030⟩,(R u113 Z2934 113)⟩,⟨⟨Z293,Z4476,Z293,Z293⟩,⟨Z1369,(R Z5525 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z6948,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z694 u16 16),(R (R Z4787 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5785,Z1500,Z1500⟩,⟨(R u113 Z2554 113),(R Z7265 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3596⟩,⟨⟨Z991,(R (R Z4864 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1763 u106 106),Z6220,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2769,(R (R Z7734 u44 44) u99 99),Z2769,Z2769⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1205 24),(R Z5375 u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2073,Z6704,Z2073,Z2073⟩,Z3011⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4588,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1406,(R Z5601 u106 106),Z1406,Z1406⟩,⟨(R (R Z2456 u44 44) u64 64),Z7039,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3319⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),Z5968,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2591 49),Z7491,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨(R u24 Z1007 24),(R (R Z4892 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1856,(R (R Z6292 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2785,(R Z7782 u99 99),Z2785,Z2785⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4322,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2212 u44 44),Z6800,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3044⟩,⟨⟨(R u12 Z475 12),(R Z4668 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1430 12),Z5674,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2502 49),(R (R (R Z7157 u44 44) u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3385⟩,⟨⟨Z921,(R (R Z4825 u8 8) u72 72),Z921,Z921⟩,⟨(R u93 Z1590 93),Z6052,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2662 124),(R (R Z7530 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3758⟩,⟨⟨Z1039,Z5093,Z1039,Z1039⟩,⟨(R u45 Z1880 45),Z6504,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u103 Z2823 103),(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4042 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,(R Z5150 u106 106),Z1139,Z1139⟩,⟨Z1971,(R Z6580 u99 99),Z1971,Z1971⟩,Z2872⟩,⟨⟨(R u65 Z232 65),Z4436,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,Z5479,Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R (R (R Z6868 u44 44) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z573 12),(R (R Z4757 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1483 29),Z5742,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2526 49),Z7240,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨Z972,(R (R Z4849 u8 8) u72 72),Z972,Z972⟩,⟨Z1723,Z6156,Z1723,Z1723⟩,⟨Z2742,(R (R Z7622 u64 64) u128 128),Z2742,Z2742⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4144,Z35,Z35⟩,⟨Z1187,Z5330,Z1187,Z1187⟩,⟨Z2047,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2047,Z2047⟩,Z2952⟩,⟨⟨(R Z297 u72 72),Z4507,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,Z5533,Z1382,Z1382⟩,⟨(R u45 Z2339 45),Z6953,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3209⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1504 29),(R Z5801 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7277 u44 44) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩,⟨⟨(R u24 Z995 24),(R (R Z4870 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1818,(R (R Z6232 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2773,Z7743,Z2773,Z2773⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4277,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1212 24),Z5380,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2121 109),Z6748,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018⟩,⟨⟨(R u1 Z408 1),Z4602,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5613,Z1410,Z1410⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7084,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4811 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5993 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2614 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3689⟩,⟨⟨Z1018,(R (R Z4897 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1860,Z6412,Z1860,Z1860⟩,⟨Z2802,(R (R (R Z7802 u44 44) u64 64) u128 128),Z2802,Z2802⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4336,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,Z5443,Z1316,Z1316⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z6811 u44 44),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z506 u76 76),Z4680,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1444,(R Z5689 u106 106),Z1444,Z1444⟩,⟨(R u113 Z2508 113),Z7180,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3434⟩,⟨⟨Z930,(R (R Z4829 u8 8) u72 72),Z930,Z930⟩,⟨(R u93 Z1594 93),Z6072,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2668 124),(R (R Z7545 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3763⟩,⟨⟨(R u29 Z1044 29),Z5111,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6524,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2832 103),(R (R Z4014 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4047 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z5161,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R (R (R Z6600 u64 64) u99 99) u128 128),Z1975,Z1975⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z269 u8 8),Z4451,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1354,Z5504,Z1354,Z1354⟩,⟨(R u109 Z2325 109),Z6906,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4762 u8 8) u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5754 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2530 49),Z7249,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3566⟩,⟨⟨Z982,(R (R Z4854 u8 8) u72 72),Z982,Z982⟩,⟨Z1736,Z6180,Z1736,Z1736⟩,⟨Z2751,(R (R Z7696 u64 64) u128 128),Z2751,Z2751⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z5348,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2057 103),Z6668,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4527 u106 106),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1388,Z5557,Z1388,Z1388⟩,⟨(R u109 Z2363 109),Z6987,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z722 u77 77),(R (R Z4797 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1508 29),Z5812,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),Z7314,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3632⟩,⟨⟨Z999,(R (R Z4875 u8 8) u72 72),Z999,Z999⟩,⟨Z1824,(R Z6260 u99 99),Z1824,Z1824⟩,⟨Z2777,Z7754,Z2777,Z2777⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4288 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5388,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2156,(R Z6755 u99 99),Z2156,Z2156⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z440 65),Z4618,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5623,Z1414,Z1414⟩,⟨(R u80 Z2479 80),Z7089,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4815 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z6008,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2649 u60 60),Z7516,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3710⟩,⟨⟨Z1025,Z5075,Z1025,Z1025⟩,⟨Z1864,Z6428,Z1864,Z1864⟩,⟨Z2815,(R (R (R Z7822 u44 44) u64 64) u128 128),Z2815,Z2815⟩,(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨Z1323,Z5453,Z1323,Z1323⟩,⟨(R u124 Z2274 124),(R Z6832 u44 44),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z510 u106 106),Z4703,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u124 Z1452 124),(R Z5710 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2513 113),(R Z7206 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3455⟩,⟨⟨Z934,(R (R Z4834 u8 8) u72 72),Z934,Z934⟩,⟨(R u80 Z1638 80),Z6088,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2673,(R Z7550 u44 44),Z2673,Z2673⟩,Z3769⟩,⟨⟨(R u93 Z1082 93),(R Z5120 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z6536 u99 99),Z1931,Z1931⟩,Z2841,(R (R (R Z4023 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z5174 u106 106),Z1148,Z1148⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u111 111),Z6616,(R (R u103 (R Z2025 u99 99) 103) u111 111),(R (R u103 (R Z2025 u99 99) 103) u111 111)⟩,(R u49 Z2895 49)⟩,⟨⟨Z283,Z4466,Z283,Z283⟩,⟨Z1358,Z5517,Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4767 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5772 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨Z986,(R (R Z4859 u8 8) u72 72),Z986,Z986⟩,⟨(R Z1759 u106 106),Z6204,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2762,(R (R (R Z7717 u44 44) u64 64) u128 128),Z2762,Z2762⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4176,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),Z5359,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2062 103),(R (R Z6688 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u79 Z340 79),Z4552,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,(R Z5591 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2383 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4801 u8 8) u72 72),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1528 93),(R (R Z5950 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩,⟨⟨Z1003,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1003,Z1003⟩,⟨Z1831,Z6276,Z1831,Z1831⟩,⟨Z2781,(R Z7771 u99 99),Z2781,Z2781⟩,(R (R Z3894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4306,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z5404,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R (R Z6763 u64 64) u128 128),Z2189,Z2189⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z455 u77 77),(R Z4656 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1421 12),Z5653,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2493 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3375⟩,⟨⟨Z906,(R (R Z4820 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1580 93),Z6024,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2653 u60 60),(R Z7522 u99 99),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3724⟩,⟨⟨Z1035,(R Z5081 u106 106),Z1035,Z1035⟩,⟨(R Z1868 u99 99),Z6444,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u103 Z2819 103),(R (R (R Z7832 u44 44) u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4384,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1330,Z5460,Z1330,Z1330⟩,⟨(R u45 Z2297 45),(R Z6841 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u79 Z550 79),Z4730,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1468 29),Z5719,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨Z959,(R (R Z4839 u8 8) u72 72),Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6113,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z7580,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨(R u24 Z1096 24),Z5127,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z6560,Z1943,Z1943⟩,(R u24 Z2847 24),(R (R Z4027 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4034 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1120,Z5144,Z1120,Z1120⟩,⟨Z1963,(R Z6572 u99 99),Z1963,Z1963⟩,(R u24 Z2859 24)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4427,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1345,(R Z5474 u106 106),Z1345,Z1345⟩,⟨(R u45 Z2306 45),(R Z6856 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z562 u76 76),(R (R Z4754 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5734 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2523 49),Z7224,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩,⟨⟨Z969,(R (R Z4845 u8 8) u72 72),Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6136 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2731,(R (R Z7611 u64 64) u128 128),Z2731,Z2731⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1158 24),Z5317,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2041,(R Z6636 u44 44),Z2041,Z2041⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z294 u72 72),(R Z4486 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1370,Z5526,Z1370,Z1370⟩,⟨(R u45 Z2336 45),Z6949,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4788 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5796 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),Z7266,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨Z992,(R (R Z4866 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1786 u39 39),Z6228,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2770,(R Z7736 u99 99),Z2770,Z2770⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4262,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1206 24),Z5376,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2082 u72 72),(R (R Z6708 u64 64) u128 128),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3012⟩,⟨⟨(R u103 Z345 103),(R Z4594 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1407,Z5602,Z1407,Z1407⟩,⟨(R (R Z2457 u16 16) u44 44),Z7045,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3320⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4807 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z5980,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),(R Z7492 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨(R u24 Z1008 24),(R (R Z4893 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1857,Z6364,Z1857,Z1857⟩,⟨Z2786,(R (R (R Z7786 u64 64) u99 99) u128 128),Z2786,Z2786⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R Z5436 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2218,(R (R Z6805 u64 64) u128 128),Z2218,Z2218⟩,Z3051⟩,⟨⟨Z478,(R Z4670 u106 106),Z478,Z478⟩,⟨Z1440,Z5676,Z1440,Z1440⟩,⟨(R u49 Z2505 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3410⟩,⟨⟨Z923,(R (R Z4826 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6060,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u124 Z2663 124),(R (R Z7532 u44 44) u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3759⟩,⟨⟨(R Z1040 u88 88),Z5101,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6508 u44 44),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2827 103),(R (R Z4009 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4043 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5153,Z1140,Z1140⟩,⟨Z1972,(R Z6588 u99 99),Z1972,Z1972⟩,Z2878⟩,⟨⟨(R Z244 u77 77),(R Z4442 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5480,Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z579 12),(R (R Z4758 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),Z5748,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2527 49),Z7242,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩,⟨⟨Z979,(R (R Z4850 u8 8) u72 72),Z979,Z979⟩,⟨Z1729,Z6160,Z1729,Z1729⟩,⟨Z2748,(R (R Z7626 u64 64) u128 128),Z2748,Z2748⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,Z5342,Z1190,Z1190⟩,⟨(R (R Z2053 u8 8) u39 39),Z6656,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2965⟩,⟨⟨Z298,Z4508,Z298,Z298⟩,⟨Z1383,(R Z5544 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2357 109),Z6954,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩,⟨⟨(R u80 Z712 80),(R (R Z4793 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),Z5803,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2574,Z7307,Z2574,Z2574⟩,Z3618⟩,⟨⟨(R u24 Z996 24),(R (R Z4871 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨Z2774,(R (R Z7747 u64 64) u128 128),Z2774,Z2774⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4278,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1214 24),Z5381,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),Z6751,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3019⟩,⟨⟨(R u1 Z414 1),Z4604,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,(R Z5618 u106 106),Z1411,Z1411⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7085,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4812 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R Z5996 u99 99),Z1553,Z1553⟩,⟨(R u113 Z2616 113),Z7512,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3690⟩,⟨⟨Z1019,(R (R Z4899 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1861,(R Z6416 u99 99),Z1861,Z1861⟩,⟨Z2805,Z7803,Z2805,Z2805⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4342 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,Z5445,Z1317,Z1317⟩,⟨(R (R Z2237 u99 99) u111 111),Z6812,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,(R u124 Z3086 124)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4686,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1446 124),Z5701,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2509 113),Z7182,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩,⟨⟨Z931,(R (R (R Z4831 u8 8) u72 72) u106 106),Z931,Z931⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6076 u44 44),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u124 Z2669 124),(R Z7546 u44 44),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3764⟩,⟨⟨(R u93 Z1070 93),Z5116,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6528,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2833 103),(R (R Z4015 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4048 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),Z5163,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1976,(R Z6604 u44 44),Z1976,Z1976⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R Z270 u8 8),Z4462,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6908 u99 99),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3158⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4763 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z5757,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2531 49),(R Z7250 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3570⟩,⟨⟨Z983,(R (R Z4855 u8 8) u72 72),Z983,Z983⟩,⟨Z1737,Z6184,Z1737,Z1737⟩,⟨Z2752,(R (R (R Z7704 u64 64) u99 99) u128 128),Z2752,Z2752⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4162 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),Z5350,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2058 103),(R (R Z6672 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2979⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z4530,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1389,(R Z5568 u106 106),Z1389,Z1389⟩,⟨(R u109 Z2364 109),(R Z6994 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4798 u8 8) u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1509 29),Z5816,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),Z7318,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1825,Z6264,Z1825,Z1825⟩,⟨Z2778,(R (R Z7758 u64 64) u128 128),Z2778,Z2778⟩,Z3883⟩⟩,⟨⟨⟨Z87,Z4294,Z87,Z87⟩,⟨Z1254,Z5389,Z1254,Z1254⟩,⟨(R Z2157 u44 44),Z6756,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z441 65),Z4620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1416 12),Z5624,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2482 u111 111) u128 128),Z7092,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4816 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z6012,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2650 u60 60),Z7517,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3715⟩,⟨⟨Z1029,Z5076,Z1029,Z1029⟩,⟨(R Z1865 u99 99),Z6432,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u103 Z2816 103),(R (R (R Z7826 u44 44) u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4366,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1327,Z5454,Z1327,Z1327⟩,⟨(R u124 Z2276 124),Z6833,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4707,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u124 Z1454 124),Z5713,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2514 113),(R Z7208 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3456⟩,⟨⟨Z936,(R (R Z4836 u8 8) u72 72),Z936,Z936⟩,⟨(R u80 Z1644 80),Z6092,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u124 Z2674 124),(R (R (R Z7551 u44 44) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3771⟩,⟨⟨(R u93 Z1083 93),Z5121,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z6540,Z1936,Z1936⟩,Z2843,(R (R (R Z4024 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1152 24),(R Z5176 u106 106),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6620,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u113 Z2921 113)⟩,⟨⟨Z290,Z4467,Z290,Z290⟩,⟨Z1359,Z5520,Z1359,Z1359⟩,⟨(R u45 Z2332 45),Z6918,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3183⟩,⟨⟨Z671,(R (R Z4784 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1495 93),Z5775,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2551 113),(R Z7257 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨Z988,(R (R (R Z4861 u8 8) u72 72) u106 106),Z988,Z988⟩,⟨(R Z1760 u106 106),(R Z6208 u44 44),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2763,Z7718,Z2763,Z2763⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4182,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z5363,Z1200,Z1200⟩,⟨(R u103 Z2064 103),Z6692,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2990⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4573,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1396,Z5597,Z1396,Z1396⟩,⟨(R u45 Z2385 45),(R (R (R Z7021 u44 44) u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z4802 u8 8) u72 72),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 Z1529 93),Z5956,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7382 u44 44) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩,⟨⟨Z1004,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1004,Z1004⟩,⟨Z1834,Z6280,Z1834,Z1834⟩,⟨Z2782,(R (R (R Z7775 u64 64) u99 99) u128 128),Z2782,Z2782⟩,Z3958⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4310,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z5413,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z6793,Z2209,Z2209⟩,(R u124 Z3033 124)⟩,⟨⟨Z459,(R Z4658 u106 106),Z459,Z459⟩,⟨Z1424,Z5654,Z1424,Z1424⟩,⟨(R u49 Z2494 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3378⟩,⟨⟨Z907,(R (R Z4821 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1581 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2654 u60 60),(R Z7524 u44 44),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3733⟩,⟨⟨(R Z1036 u88 88),Z5084,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1869 u99 99),(R (R Z6448 u64 64) u128 128),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2820,(R (R Z7836 u64 64) u128 128),Z2820,Z2820⟩,(R (R Z4005 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4418,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,Z5462,Z1335,Z1335⟩,⟨(R u45 Z2298 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4731,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1469 29),Z5721,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2519 113),Z7216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩,⟨⟨Z960,(R (R Z4840 u8 8) u72 72),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6115,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),Z7582,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩,⟨⟨(R u24 Z1107 24),Z5129,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1945,Z6564,Z1945,Z1945⟩,(R u24 Z2850 24),(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4035 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1127,Z5146,Z1127,Z1127⟩,⟨Z1966,(R (R Z6573 u44 44) u99 99),Z1966,Z1966⟩,Z2867⟩,⟨⟨(R u1 Z195 1),Z4430,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1346,Z5475,Z1346,Z1346⟩,⟨(R u45 Z2312 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3105⟩,⟨⟨(R u12 Z567 12),(R (R Z4755 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1476 29),(R Z5736 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2524 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨Z970,(R (R Z4847 u8 8) u72 72),Z970,Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R Z7612 u44 44),Z2734,Z2734⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z5323,Z1167,Z1167⟩,⟨Z2042,(R Z6644 u44 44),Z2042,Z2042⟩,Z2942⟩,⟨⟨(R Z295 u72 72),Z4490,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,Z5531,Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R Z6950 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z696,(R (R Z4789 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1502 29),(R Z5798 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),Z7269,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨Z993,(R (R Z4867 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1788 u39 39),(R (R Z6229 u64 64) u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2771,(R (R (R Z7740 u64 64) u99 99) u128 128),Z2771,Z2771⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1208 24),Z5377,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2083,(R (R Z6712 u64 64) u128 128),Z2083,Z2083⟩,Z3016⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4595 u106 106),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1408,Z5604,Z1408,Z1408⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7054,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4808 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5988,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2605 113),(R Z7494 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩,⟨⟨Z1009,(R (R Z4894 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1858,(R (R Z6400 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2787,(R (R (R Z7790 u64 64) u99 99) u128 128),Z2787,Z2787⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4332,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z5438,Z1304,Z1304⟩,⟨Z2219,Z6807,Z2219,Z2219⟩,(R u124 Z3080 124)⟩,⟨⟨Z491,(R Z4671 u106 106),Z491,Z491⟩,⟨Z1441,Z5678,Z1441,Z1441⟩,⟨(R u113 Z2506 113),Z7175,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3432⟩,⟨⟨Z926,(R (R Z4827 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1592 93),Z6064,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2664,(R Z7533 u99 99),Z2664,Z2664⟩,Z3760⟩,⟨⟨(R Z1041 u88 88),Z5103,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),Z6512,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2829 103),(R (R Z4010 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4044 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),(R Z5158 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1973,(R Z6592 u99 99),Z1973,Z1973⟩,(R Z2887 u128 128)⟩,⟨⟨Z247,Z4446,Z247,Z247⟩,⟨Z1350,(R Z5490 u106 106),Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4759 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5749,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2528 49),Z7245,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3559⟩,⟨⟨Z980,(R (R (R Z4852 u8 8) u72 72) u106 106),Z980,Z980⟩,⟨Z1730,Z6164,Z1730,Z1730⟩,⟨Z2749,(R (R Z7629 u64 64) u128 128),Z2749,Z2749⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,Z5343,Z1192,Z1192⟩,⟨(R (R Z2055 u8 8) u39 39),Z6660,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z299 u72 72),Z4511,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1384,(R Z5552 u106 106),Z1384,Z1384⟩,⟨(R u109 Z2358 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3228⟩,⟨⟨(R u80 Z713 80),(R (R Z4794 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1506 29),Z5805,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2575,Z7310,Z2575,Z2575⟩,Z3619⟩,⟨⟨Z997,(R (R Z4872 u8 8) u72 72),Z997,Z997⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨Z2775,(R Z7748 u44 44),Z2775,Z2775⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4280,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1216 24),(R Z5383 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2128 109),Z6753,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z429,Z4608,Z429,Z429⟩,⟨Z1412,Z5619,Z1412,Z1412⟩,⟨(R u80 Z2474 80),(R Z7086 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4813 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z6000,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2626 u99 99),(R Z7513 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3691⟩,⟨⟨Z1023,(R (R Z4900 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1862,Z6420,Z1862,Z1862⟩,⟨Z2809,(R (R Z7807 u64 64) u128 128),Z2809,Z2809⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4343 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z5447 u106 106),Z1321,Z1321⟩,⟨(R (R Z2240 u99 99) u111 111),(R (R Z6817 u64 64) u128 128),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4690,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 Z1448 124),Z5703,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2510 113),Z7204,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩,⟨⟨Z932,(R (R Z4832 u8 8) u72 72),Z932,Z932⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨(R u124 Z2671 124),(R Z7548 u44 44),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3765⟩,⟨⟨(R u93 Z1076 93),Z5117,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R (R Z6532 u64 64) u128 128),Z1924,Z1924⟩,Z2835,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4125,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z5164,Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6608,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z281,Z4463,Z281,Z281⟩,⟨Z1356,Z5512,Z1356,Z1356⟩,⟨Z2329,(R Z6910 u44 44),Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4764 u8 8) u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1490 93),(R Z5768 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2532 49),Z7251,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩,⟨⟨Z984,(R (R Z4857 u8 8) u72 72),Z984,Z984⟩,⟨Z1750,Z6196,Z1750,Z1750⟩,⟨Z2754,Z7709,Z2754,Z2754⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4164 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),Z5351,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2059 103),Z6676,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u124 Z2983 124)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4546,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1391,Z5588,Z1391,Z1391⟩,⟨(R u109 Z2365 109),(R (R (R Z7008 u64 64) u99 99) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3237⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4799 u8 8) u72 72),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1510 29),(R Z5848 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),Z7330,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,(R Z6268 u44 44),Z1828,Z1828⟩,⟨Z2779,(R (R Z7762 u64 64) u128 128),Z2779,Z2779⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4297,Z88,Z88⟩,⟨(R u29 Z1255 29),(R Z5399 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),Z6758,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u65 Z446 65),(R Z4650 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R Z5634 u106 106),Z1418,Z1418⟩,⟨(R u49 Z2490 49),Z7093,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨Z894,(R (R Z4817 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1566 29),Z6016,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2651,Z7520,Z2651,Z2651⟩,Z3716⟩,⟨⟨Z1030,Z5078,Z1030,Z1030⟩,⟨(R Z1866 u99 99),Z6436,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2817,(R (R (R Z7829 u44 44) u64 64) u128 128),Z2817,Z2817⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4368,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1328,Z5455,Z1328,Z1328⟩,⟨(R u124 Z2285 124),Z6834,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3094 124)⟩,⟨⟨Z512,Z4718,Z512,Z512⟩,⟨(R u124 Z1457 124),Z5715,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2515 113),Z7210,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩,⟨⟨Z941,(R (R Z4837 u8 8) u72 72),Z941,Z941⟩,⟨(R (R Z1654 u88 88) u128 128),Z6096,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2677,Z7555,Z2677,Z2677⟩,Z3773⟩,⟨⟨Z1091,Z5125,Z1091,Z1091⟩,⟨Z1937,(R Z6544 u44 44),Z1937,Z1937⟩,(R u24 Z2844 24),(R (R Z4025 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1153 24),(R Z5177 u106 106),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u111 111),Z6624,(R (R u103 (R Z2028 u99 99) 103) u111 111),(R (R u103 (R Z2028 u99 99) 103) u111 111)⟩,(R u113 Z2927 113)⟩,⟨⟨Z291,Z4470,Z291,Z291⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R (R Z6931 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3201⟩,⟨⟨(R Z692 u16 16),(R (R Z4785 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),Z5779,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R Z7259 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z989,(R (R Z4862 u8 8) u72 72),Z989,Z989⟩,⟨Z1761,Z6212,Z1761,Z1761⟩,⟨Z2764,(R (R Z7722 u64 64) u128 128),Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1202 24),Z5369,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2068,Z6696,Z2068,Z2068⟩,(R Z2997 u106 106)⟩,⟨⟨(R u103 Z342 103),Z4576,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1400,Z5598,Z1400,Z1400⟩,⟨(R u45 Z2394 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R (R Z4803 u8 8) u72 72),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 Z1530 93),Z5960,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),(R (R Z7387 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩,⟨⟨Z1005,(R (R Z4889 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1837,Z6284,Z1837,Z1837⟩,⟨Z2783,(R (R Z7776 u44 44) u99 99),Z2783,Z2783⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4318,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z5414,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),Z6795,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u12 Z471 12),(R Z4659 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),(R Z5656 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2495 49),(R (R (R Z7144 u64 64) u99 99) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3382⟩,⟨⟨Z908,(R (R Z4822 u8 8) u72 72),Z908,Z908⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6032,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u124 Z2659 124),Z7525,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3735⟩,⟨⟨(R Z1037 u88 88),Z5087,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,Z6496,Z1871,Z1871⟩,⟨(R u103 Z2821 103),(R (R Z7842 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4420,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨(R u45 Z2300 45),(R Z6848 u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u79 Z555 79),Z4732,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1471 29),Z5723,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2520 113),Z7217,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩,⟨⟨Z962,(R (R (R Z4842 u8 8) u72 72) u106 106),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩,⟨⟨(R u24 Z1108 24),Z5137,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1948,(R (R Z6565 u64 64) u128 128),Z1948,Z1948⟩,Z2852,(R (R Z4030 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4036 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,Z5147,Z1128,Z1128⟩,⟨Z1969,(R (R Z6576 u44 44) u99 99),Z1969,Z1969⟩,Z2869⟩,⟨⟨(R u65 Z221 65),Z4433,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z5477,Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R Z6863 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z568 12),(R (R Z4756 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),(R Z5737 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),Z7238,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨Z971,(R (R Z4848 u8 8) u72 72),Z971,Z971⟩,⟨Z1712,Z6152,Z1712,Z1712⟩,⟨Z2736,(R (R (R Z7617 u44 44) u64 64) u128 128),Z2736,Z2736⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4143,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,Z5328,Z1186,Z1186⟩,⟨Z2044,(R Z6648 u44 44),Z2044,Z2044⟩,Z2946⟩,⟨⟨(R Z296 u72 72),Z4506,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,Z5532,Z1381,Z1381⟩,⟨(R u45 Z2338 45),(R Z6952 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 Z708 80),(R (R Z4790 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R Z5800 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2557 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨(R u24 Z994 24),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1789,(R (R Z6231 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2772,(R Z7741 u44 44),Z2772,Z2772⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4276,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1210 24),Z5378,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2084 45),Z6714,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3017⟩,⟨⟨Z406,(R Z4596 u106 106),Z406,Z406⟩,⟨Z1409,(R Z5610 u106 106),Z1409,Z1409⟩,⟨(R (R Z2459 u16 16) u64 64),Z7082,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4809 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5992,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),Z7495,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3677⟩,⟨⟨Z1017,(R (R Z4896 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1859,Z6408,Z1859,Z1859⟩,⟨Z2796,(R Z7797 u44 44),Z2796,Z2796⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4333,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z5442,Z1307,Z1307⟩,⟨Z2225,Z6810,Z2225,Z2225⟩,(R u124 Z3081 124)⟩,⟨⟨Z502,Z4676,Z502,Z502⟩,⟨(R u124 Z1443 124),Z5679,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2507 113),Z7178,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3433⟩,⟨⟨Z927,(R (R Z4828 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6068 u99 99),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u124 Z2665 124),(R (R (R Z7538 u64 64) u99 99) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3762⟩,⟨⟨Z1042,Z5106,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z6516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2830 103),(R (R Z4012 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z5159,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1974,(R Z6596 u99 99),Z1974,Z1974⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z267,Z4450,Z267,Z267⟩,⟨Z1353,(R Z5493 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2323 109),Z6903,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z4761 u8 8) u72 72) u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5752,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2529 49),(R Z7248 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3564⟩,⟨⟨Z981,(R (R Z4853 u8 8) u72 72),Z981,Z981⟩,⟨Z1735,(R (R Z6168 u64 64) u128 128),Z1735,Z1735⟩,⟨Z2750,(R Z7690 u44 44),Z2750,Z2750⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R Z5345 u106 106),Z1193,Z1193⟩,⟨(R Z2056 u8 8),Z6664,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u124 Z2973 124)⟩,⟨⟨Z300,(R Z4526 u106 106),Z300,Z300⟩,⟨Z1385,Z5553,Z1385,Z1385⟩,⟨(R u109 Z2359 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z714,(R (R Z4795 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1507 29),Z5806,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),(R Z7311 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨Z998,(R (R Z4874 u8 8) u72 72),Z998,Z998⟩,⟨Z1822,Z6256,Z1822,Z1822⟩,⟨Z2776,(R (R (R Z7753 u44 44) u64 64) u128 128),Z2776,Z2776⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1219 24),Z5386,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2133 u106 106),Z6754,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z434 65),Z4616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5621,Z1413,Z1413⟩,⟨(R u80 Z2476 80),(R Z7088 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4814 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z6004 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2628,(R Z7515 u44 44),Z2628,Z2628⟩,Z3708⟩,⟨⟨Z1024,(R (R Z4903 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1863,(R Z6424 u44 44),Z1863,Z1863⟩,⟨(R Z2810 u39 39),(R (R Z7811 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4356,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,Z5448,Z1322,Z1322⟩,⟨(R (R Z2241 u99 99) u111 111),Z6831,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,(R u124 Z3088 124)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4702,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1450,Z5708,Z1450,Z1450⟩,⟨(R u113 Z2511 113),Z7205,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨Z933,(R (R Z4833 u8 8) u72 72),Z933,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),Z6084,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u124 Z2672 124),(R Z7549 u44 44),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3767⟩,⟨⟨(R u93 Z1077 93),Z5118,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,(R Z6533 u99 99),Z1925,Z1925⟩,Z2840,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R Z5172 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u111 111),Z6612,(R (R u103 (R Z2024 u99 99) 103) u111 111),(R (R u103 (R Z2024 u99 99) 103) u111 111)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z282,Z4464,Z282,Z282⟩,⟨Z1357,(R Z5514 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2330 45),Z6911,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4766 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5770 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z7255,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3574⟩,⟨⟨Z985,(R (R Z4858 u8 8) u72 72),Z985,Z985⟩,⟨Z1751,(R Z6200 u99 99),Z1751,Z1751⟩,⟨Z2757,(R (R Z7711 u64 64) u128 128),Z2757,Z2757⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4171,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),Z5353,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2061 103),Z6680,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 Z2985 124)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z4548,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1394,Z5589,Z1394,Z1394⟩,⟨(R Z2381 u106 106),Z7011,(R Z2381 u106 106),(R Z2381 u106 106)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4800 u8 8) u72 72),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1527 93),(R Z5852 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7369 u64 64) u99 99) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,Z6272,Z1830,Z1830⟩,⟨Z2780,(R (R Z7769 u44 44) u99 99),Z2780,Z2780⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4300,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1278,(R Z5401 u106 106),Z1278,Z1278⟩,⟨(R Z2159 u44 44),Z6762,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u65 Z447 65),(R Z4654 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1419 12),(R Z5636 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2491 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3359⟩,⟨⟨Z905,(R (R (R Z4819 u8 8) u72 72) u106 106),Z905,Z905⟩,⟨(R u29 Z1568 29),Z6020,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2652 u60 60),(R (R Z7521 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3722⟩,⟨⟨Z1031,Z5079,Z1031,Z1031⟩,⟨(R Z1867 u99 99),Z6440,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2818,(R (R (R Z7831 u44 44) u64 64) u128 128),Z2818,Z2818⟩,(R (R Z4003 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4380,Z177,Z177⟩,⟨Z1329,(R Z5457 u106 106),Z1329,Z1329⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6838 u64 64) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u12 Z522 12),Z4720,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1460 u76 76),(R Z5718 u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2516 113),Z7212,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨Z957,(R (R Z4838 u8 8) u72 72),Z957,Z957⟩,⟨Z1659,(R (R Z6100 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u49 Z2682 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨Z1095,Z5126,Z1095,Z1095⟩,⟨Z1940,Z6548,Z1940,Z1940⟩,Z2846,(R (R Z4026 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1154 24),Z5192,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R Z6628 u64 64) u128 128),(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R u103 (R Z2029 u99 99) 103) u111 111)⟩,(R u113 Z2928 113)⟩,⟨⟨Z292,Z4471,Z292,Z292⟩,⟨Z1368,Z5523,Z1368,Z1368⟩,⟨(R u45 Z2334 45),Z6946,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3202⟩,⟨⟨(R Z693 u16 16),(R (R Z4786 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5784,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7264 u64 64) u99 99) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3593⟩,⟨⟨(R u24 Z990 24),(R (R Z4863 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1762 u106 106),Z6216,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2768,(R (R Z7726 u64 64) u128 128),Z2768,Z2768⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4188,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1203 24),Z5373,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2070,(R (R Z6700 u64 64) u128 128),Z2070,Z2070⟩,Z2999⟩,⟨⟨(R u79 Z343 79),Z4584,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,Z5599,Z1403,Z1403⟩,⟨Z2435,(R (R Z7035 u64 64) u128 128),Z2435,Z2435⟩,Z3318⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z4804 u8 8) u72 72),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1531 93),Z5964,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),Z7490,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨(R u24 Z1006 24),(R (R Z4890 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1855,Z6288,Z1855,Z1855⟩,⟨Z2784,(R (R (R (R Z7781 u44 44) u64 64) u99 99) u128 128),Z2784,Z2784⟩,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4320,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z5433,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),(R Z6799 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u12 Z472 12),(R Z4666 u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1427 12),(R Z5673 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2497 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3384⟩,⟨⟨Z920,(R (R Z4824 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1583 93),Z6036,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2660,Z7527,Z2660,Z2660⟩,Z3756⟩,⟨⟨(R Z1038 u88 88),Z5091,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1879 45),(R Z6500 u99 99),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2822,(R (R Z7848 u64 64) u128 128),Z2822,Z2822⟩,(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4422,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1342,(R Z5466 u106 106),Z1342,Z1342⟩,⟨(R u45 Z2302 45),(R (R Z6849 u44 44) u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u79 Z556 79),(R (R Z4752 u8 8) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1472 29),Z5724,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2521 113),Z7219,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨Z967,(R (R Z4843 u8 8) u72 72),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩,⟨⟨(R u24 Z1111 24),Z5138,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1951,(R (R Z6567 u64 64) u128 128),Z1951,Z1951⟩,(R u24 Z2853 24),(R (R Z4031 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24865 ok24865)
