import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s36527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 91277957880799342247591950) (lf 117661435084876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966907023) (lf 1130484879725854732) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 8781388851895389683734) (lf 16040911023) (lf 16040911023))) (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 1117002666804314152) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608356753915930) (lf 1130531060959739942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1117027414004498612) (lf 1062939679261327396) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570224147) (lf 783720904101576748) (lf 5570224147) (lf 5570224147)) (node (lf 2056363) (lf 819750796135940142) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (node (lf 136904835801273) (lf 140749300170800) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035927981531652258) (lf 95669054717996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 918844280784126024) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621449416) (lf 738667310071709708) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3547567) (lf 130856380121168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513271053890756680) (lf 1130494775464869902) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577312604388730732592) (lf 1044953870872936470) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 909820592747806859) (lf 13087703092) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512784544503578662) (lf 131948912312360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 1130538758212337712) (lf 6241820749) (lf 6241820749)) (node (lf 113039213249465437307715638) (lf 9076861023945032040484) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 118209782145159) (lf 918829992434565166) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 1080959575597514798) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 1152999579059339272) (lf 16443547813) (lf 16443547813)) (node (lf 14020088513050675347516) (lf 891820490707484740) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10920940892388331929608) (lf 109962840309806) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729796874249) (lf 1117004865827668044) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 1044953870201847820) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490073) (lf 9076897092324469669996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914795126824) (lf 94564442800168) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 138003206012948) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 7305703376888051138596) (lf 1990771) (lf 1990771))) (node (node (lf 13758472325) (lf 14362894422) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 810742497369554988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348688) (lf 138003206406212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805189939383) (lf 1062950678270148646) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 112161125466188) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1144013269855010868) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 882806691161735176) (lf 15638257863) (lf 15638257863)) (node (lf 14093884496544902398014) (lf 130856380727406) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 90673421238059478307651620) (lf 131953475846196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1117024657037197396) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 9002749776382260445198) (lf 132507057627309) (lf 132507057627309)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 900819985864507432) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1130511269615927332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 140749837729828) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1433743) (lf 107213926793256) (lf 1433743) (lf 1433743)) (node (lf 1007677) (lf 9371864818334892130348) (lf 1007677) (lf 1007677)) (node (lf 1990885) (lf 16846094416) (lf 1990885) (lf 1990885)) (node (lf 136905775554745) (lf 101166881570864) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026919682631049378) (lf 1135039060579942512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 109957605818432) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 1044953869933412360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224751857) (lf 8560181070686570725444) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 130304812884133) (lf 688192) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625468997) (lf 1130500272620437512) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438291503) (lf 738671708118220820) (lf 69826438291503) (lf 69826438291503)) (lf 3473729)))) (node (node (node (node (lf 286727) (lf 3375445) (lf 286727) (lf 286727)) (node (lf 97318524510351) (lf 138552156323916) (lf 97318524510351) (lf 97318524510351)) (node (lf 122059348295822) (lf 138001058463756) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946281) (lf 972874286601994262) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2751537157) (lf 3383707) (lf 2751537157) (lf 2751537157)) (node (lf 103915996881045) (lf 963882476215304232) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1130538757541249062) (lf 2056413) (lf 2056413)) (node (lf 69827109511283) (lf 140748494864420) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 1135002771931004974) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 1130537662727225452) (lf 7315693605) (lf 7315693605)) (node (lf 9445854497302006923448) (lf 140751985311792) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663461) (lf 109962706092076) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036103) (lf 9298077857433082495048) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 1153012773467504652) (lf 15906726091) (lf 15906726091)) (node (lf 3293449) (lf 1071986461069115472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 17046683744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1130512367651176462) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419363561) (lf 1153051257046138902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1206988890263601156) (lf 524323) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135802102669491) (lf 1117024657037197352) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810637) (lf 16845832272) (lf 1810637) (lf 1810637)) (node (lf 140204444672231) (lf 1153056755543883812) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 963870385950048390) (lf 13086916672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 819754094670823476) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 972867688592605192) (lf 7449944167) (lf 7449944167)) (node (lf 141304224719085) (lf 1062957276547874884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745468587) (lf 11677728814) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 1117004865827766348) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 6051198666989325418510) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 95661806960680) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248672278) (lf 140754333892628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 8707655926492527198244) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988677) (lf 1597536) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 819749696624312364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 1130537660042870852) (lf 876645) (lf 876645)) (node (lf 9150697582724241866934) (lf 1107976775717748774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1116991671688233012) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1044936277747367944) (lf 16040911015) (lf 16040911015)) (node (lf 141304358953151) (lf 1062977067757174888) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 97318390292645) (lf 12214337590) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 9372026971011221946454) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 828759097989267470) (lf 139104127393965) (lf 139104127393965)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 11363464594523139899412) (lf 109955995140136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136354006221000) (lf 1130531060825522212) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434528969722038816768052) (lf 8560172045895129923620) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171597) (lf 109962102112296) (lf 1171597) (lf 1171597)) (node (lf 1007679) (lf 9371909854331165917228) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 138005084799056) (lf 1990887) (lf 1990887)) (node (lf 136905775456473) (lf 1071957878195994672) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1368103) (lf 11677319208) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1135019264605519936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 9076861008551869251592) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304291885296) (lf 1044953873959944260) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8707655931444491223180) (lf 16643981376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 891787497707888648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 101165002522644) (lf 132507192090799) (lf 132507192090799)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 16107044948) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978770662473870) (lf 138003205947404) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913457) (lf 118759605059606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13490004101) (lf 13086556195) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 1135019264605519912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 1130511270421233712) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 1098997067341004836) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147925139) (lf 107213927219244) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 9298077843139431333934) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 140754334613612) (lf 15906709733) (lf 15906709733)) (node (lf 1040507) (lf 8781713125362212110384) (lf 1040507) (lf 1040507))) (node (node (lf 57727649128487) (lf 11543511084) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 1080973869248675912) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 882806691430170636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244301) (lf 1062977069904658536) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688749) (lf 138555109113976) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089988771729391762) (lf 1130533258372415502) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507057856689) (lf 7305658340891777351716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1207006484530044932) (lf 13423370312) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101717107859607) (lf 1144052852273938472) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 138004682702958) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440055) (lf 8560081975002093977638) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 18790645768) (lf 131952334995520) (lf 18790645768) (lf 18790645768)) (node (lf 17114325167) (lf 7896125296833490157620) (lf 17114325167) (lf 17114325167)) (node (lf 7986864231) (lf 828753600028393480) (lf 7986864231) (lf 7986864231)) (node (lf 9445872513900345000124) (lf 1098987173078532166) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 9372026965513663807564) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 828752500919402510) (lf 139104127639757) (lf 139104127639757)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 95663954444328) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1130512368188047382) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1153018272636338212) (lf 2007157) (lf 2007157))) (node (node (lf 1215997189164187654) (lf 16643981379) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136351858475188) (lf 900814489917128748) (lf 136351858475188) (lf 136351858475188)) (node (lf 876647) (lf 118760543928347) (lf 876647) (lf 876647)) (node (lf 66528440393833) (lf 1071975469710950438) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274378863047984037892) (lf 1144026466477916236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1135007169977516086) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 882780299124572168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445881521099734106334) (lf 1099008063799459948) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130303739125925) (lf 117659958689846) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 137997836312584) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368015970476) (lf 140747018469390) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 136347495432232) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 1130538757407031332) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 972886382169604132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1450127) (lf 112163272884264) (lf 1450127) (lf 1450127)) (node (lf 1548467) (lf 1144008871808598060) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 138004548747372) (lf 1925315) (lf 1925315)) (node (lf 141303956283609) (lf 972885283463266352) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88859811084653856798556166) (lf 13690830888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504451858498) (lf 139646433132608) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789388489) (lf 6051207673089068548108) (lf 132506789388489) (lf 132506789388489)) (node (lf 3187075) (lf 1153051260133146692) (lf 3187075) (lf 3187075))) (node (node (lf 1433647) (lf 13422461000) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 138003205914632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 6125057705276382412822) (lf 17114734831) (lf 17114734831)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 131403384971407) (lf 14362083414) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 1130537656284774412) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 140749837615126) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 138546787287080) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1130531061630828592) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 8781695104366632828964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838659603) (lf 1135014320024813612) (lf 5838659603) (lf 5838659603)) (node (lf 1548461) (lf 1135002771931168814) (lf 1548461) (lf 1548461)) (node (lf 16443613413) (lf 140754334679156) (lf 16443613413) (lf 16443613413)) (node (lf 2056427) (lf 9076870037741356564528) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 139649520484396) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 9372062992111659581512) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 140749837533196) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326223) (lf 8781713156148537688168) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 810742494416699432) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200348022960848916) (lf 138001058529300) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919587504) (lf 9002758795676143108132) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11610988683) (lf 1335380) (lf 11610988683) (lf 11610988683)) (node (lf 135801968418983) (lf 810742495222071340) (lf 135801968418983) (lf 135801968418983)) (node (lf 2089183) (lf 1130512371275055172) (lf 2089183) (lf 2089183)) (node (lf 135805995245751) (lf 1153018272770555942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1810573) (lf 918844280247222307) (lf 1810573) (lf 1810573)) (node (lf 175926223028284) (lf 963869282075836468) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798631) (lf 828759097586614280) (lf 7986798631) (lf 7986798631)) (node (lf 69826975227999) (lf 130854232637520) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 59926672416805) (lf 112162266251316) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 1144031961552699476) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 972867688995258382) (lf 132507057823949) (lf 132507057823949)) (lf 3506473))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 900818886352863272) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 140754333909014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867093) (lf 118759605174308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 16913031292) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 918828888426643500) (lf 516157) (lf 516157)) (node (lf 942115) (lf 1130537660177088582) (lf 942115) (lf 942115)) (node (lf 206716307144808) (lf 1153051258119880742) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 125906229502117) (lf 138551552344148) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 100062001266742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129453998121) (lf 972886380290555912) (lf 62129453998121) (lf 62129453998121)) (node (lf 9408965512754617893054) (lf 140753864425588) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103915728511117) (lf 138550679928886) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 1130480481410842632) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856929839) (lf 6493992585651732906004) (lf 62129856929839) (lf 62129856929839)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 109956800512040) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 1130511269750145062) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 9076689887159191650340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1450121) (lf 131954482479144) (lf 1450121) (lf 1450121)) (node (lf 1564843) (lf 810743596881182766) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 17181638683) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905641107641) (lf 118759067615280) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 127005875364007) (lf 16107044904) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 136347495694400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 6493992581253686394892) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 1062968272603676742) (lf 3318163) (lf 3318163))) (node (node (lf 61026049810471) (lf 136352864600136) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 1130537656016338952) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773485231) (lf 7305649325995941199894) (lf 140203773485231) (lf 140203773485231)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169870) (lf 13690994764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 1130493675819008012) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 1153011674626949142) (lf 17114718383) (lf 17114718383))) (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 1135017065582231592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 1130533259983028262) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980596) (lf 1071946878650286116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065187498) (lf 95663149285422) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (node (lf 9445854497302812360888) (lf 1044953872617766960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1035923583015338118) (lf 98967589650476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 918844281589432392) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 972867688861040652) (lf 1925227) (lf 1925227)) (node (lf 3178761) (lf 17181638736) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 16107044960) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078755400) (lf 1130500273023090702) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 1062968269382451222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 136347495694376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369941) (lf 140754334122032) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672243) (lf 1153051257985663012) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100065692762246) (lf 100066497396790) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592303) (lf 1135002771931267118) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845)) (node (lf 14020088513050675216444) (lf 107764488208452) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1400875) (lf 112161863598126) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1135019264605585484) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 1062968268711362572) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178789) (lf 1153055660864077932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 11216124835161333678120) (lf 1080958476085461032) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 792723699739787300) (lf 7986913395) (lf 7986913395))) (node (node (lf 1417357) (lf 786467) (lf 1417357) (lf 1417357)) (node (lf 9076653869361651925142) (lf 9297969755648862617644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818512) (lf 1130531062973005892) (lf 193520556818512) (lf 193520556818512)) (node (lf 9372063017957968363734) (lf 140749837746214) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 417827) (lf 112155823800387) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9150548929844295155764) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 891813890416492552) (lf 15638257831) (lf 15638257831)) (node (lf 14093884496544365527102) (lf 134154915610740) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 90673421184014633310388236) (lf 136351522422836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 1135039055815114836) (lf 1679563) (lf 1679563)) (node (lf 139104127590605) (lf 9076536752677232869390) (lf 139104127590605) (lf 139104127590605)) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3309941) (lf 1543626759) (lf 1543626759)) (node (lf 29140480991253) (lf 918834384642424872) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 1130512369127571492) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329169461) (lf 7305793448880598712356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222795) (lf 107214061027368) (lf 11745222795) (lf 11745222795)) (node (lf 516147) (lf 94564443127852) (lf 516147) (lf 516147)) (node (lf 1876163) (lf 138004279394384) (lf 1876163) (lf 1876163)) (node (lf 141303956300009) (lf 118759605272624) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1026915284114751620) (lf 1135043453861691459) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 112155823800384) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751456828358694338600) (lf 1062968268442927112) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 1157564759124410608) (lf 118760409792580) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 130303739076749) (lf 14362001472) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 138001058430984) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666995246) (lf 972867689397911572) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3506497)))) (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 105015240155303) (lf 139651667968076) (lf 105015240155303) (lf 105015240155303)) (node (lf 130855441318030) (lf 1130511268005314572) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946257) (lf 8707655918795945803798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 134702322458773) (lf 112156629106728) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (node (lf 66528440377431) (lf 1044953871812460580) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 945853788350218387) (lf 918841537910636588) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389140541) (lf 7527172397661583638574) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1108015258624950299) (lf 7852564549) (lf 7852564549)) (node (lf 9445854496202495295672) (lf 8707908134668730171440) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 9371864833728054919240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 828759097855049740) (lf 15906726059) (lf 15906726059)) (node (lf 3326217) (lf 1108015258624950352) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 137998239399950) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 6494001601647080685604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1207006482449645572) (lf 1335360) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015777091751) (lf 1144046255204073512) (lf 105015777091751) (lf 105015777091751)) (node (lf 2072797) (lf 16846094520) (lf 2072797) (lf 2072797)) (node (lf 140204444672215) (lf 828759099599880230) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117659959222406) (lf 117658683621440) (lf 117659959222406) (lf 117659959222406)) (node (lf 8523341871) (lf 98962489475124) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 9002749773083725561864) (lf 7986815079) (lf 7986815079)) (node (lf 141304224653501) (lf 1098986073566904388) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11611234443) (lf 131953073193006) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 1135019264605683788) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 6051207674188580175886) (lf 139104396091627) (lf 139104396091627)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 900815587817930792) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1130494776001740822) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 8781442902787499622436) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472325) (lf 16107044931) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297269) (lf 94564442964012) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 1130538759554515012) (lf 942181) (lf 942181)) (node (lf 9372063017957162926262) (lf 140748629082150) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1466531) (lf 1117004868713644108) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1135006070466150452) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1062950676256882696) (lf 16577781959) (lf 16577781959)) (node (lf 141304358887647) (lf 1071984267011932264) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 97318390292621) (lf 109963377180726) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 1117024657037197408) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 972874286065123342) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950764785684) (lf 112155286831144) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136354006221000) (lf 1130533259848810532) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187076642734132) (lf 8781532974780047196196) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11879440525) (lf 109955995164712) (lf 11879440525) (lf 11879440525)) (node (lf 417835) (lf 1080958476085887020) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 138005219033168) (lf 1892547) (lf 1892547)) (node (lf 136905775456441) (lf 1098979475960266800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30239724216359) (lf 12214255656) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 6443139136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 1153051256106614792) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304291852528) (lf 1062968272469459012) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 8707709976289488486540) (lf 16912449600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1130512367248523272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735783) (lf 118759605043220) (lf 140203907735783) (lf 140203907735783)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 16643981396) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 1130531059214909452) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 1044936278686892054) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 109960357789828) (lf 327715) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002839869819446395028) (lf 1144026463994478632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 1108004266595762212) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147925125) (lf 1080958479508570156) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 9371864819434403758126) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645)) (node (lf 2072827) (lf 9003074054247129382960) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241161) (lf 131952938975276) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1117002666804510792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 101164465651724) (lf 1941613) (lf 1941613)) (node (lf 3162383) (lf 140753059381352) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158341) (lf 140754333843470) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347121) (lf 747687703466000420) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1155211) (lf 13691543628) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 783720897457799212) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604055) (lf 138005085356148) (lf 8523604055) (lf 8523604055)) (node (lf 136905775308983) (lf 8707655927592038826022) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1220749) (lf 136350381572160) (lf 1220749) (lf 1220749)) (node (lf 139650796011694) (lf 918833286473154612) (lf 139650796011694) (lf 139650796011694)) (node (lf 7449927751) (lf 972868788104249352) (lf 7449927751) (lf 7449927751)) (node (lf 9445872513899808129212) (lf 14497022032) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 9298276018015710412876) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 7231862345302922264590) (lf 139104127639725) (lf 139104127639725)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 1116988373152940072) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 137998776270870) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867123) (lf 882806693040783396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 148435076464646) (lf 16644595832) (lf 148435076464646) (lf 148435076464646)) (node (lf 136351858475188) (lf 8855337969871575646252) (lf 136351858475188) (lf 136351858475188)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183)) (node (lf 1693419988264583272) (lf 140751985229862) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88255274414891845003001860) (lf 117658683621460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 9298059833138968330294) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 972885280778911752) (lf 1908841) (lf 1908841)) (node (lf 9445881521099734106302) (lf 1108015263054217324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103915728511141) (lf 12214599734) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710789) (lf 16844980251) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298226494919463764140) (lf 1044953870336065550) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 138546787123240) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 140754334023716) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 8560181053094384680996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155209) (lf 10939433000) (lf 1155209) (lf 1155209)) (node (lf 1548459) (lf 9150666019036560490540) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 138004682965102) (lf 1925283) (lf 1925283)) (node (lf 141303956283577) (lf 1153029268558086192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88859811120682653817520134) (lf 688168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 1135024762163740736) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899593) (lf 972859992279531532) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195139) (lf 118760544010310) (lf 3195139) (lf 3195139))) (node (node (lf 26941189316623) (lf 117661166649416) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1130531058946473992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 6493992586751244533782) (lf 140203907735727) (lf 140203907735727)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 131404458746023) (lf 131955757547606) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 1130538755796418572) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129454063665) (lf 972885281718435862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258023) (lf 1080981565829988392) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321749) (lf 1130533260654116912) (lf 6510321749) (lf 6510321749)) (node (lf 113039213253971786519593046) (lf 9003056033251550101540) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 5838659591) (lf 1144008874291871788) (lf 5838659591) (lf 5838659591)) (node (lf 16980091053) (lf 8855401021365870575662) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 140754334695542) (lf 15906676933) (lf 15906676933)) (node (lf 2072701) (lf 1153052358302613552) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128457) (lf 98967723868206) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 9372081006510169096264) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 972885281047347212) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375385) (lf 9076861061328427384936) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 62125695672361) (lf 94562295316520) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509879316) (lf 1130511268542185492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837104) (lf 1153012775078117412) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13758472331) (lf 688195) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322663) (lf 7379508371979579588652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348688) (lf 138001863278660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323415) (lf 882806693175001126) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 120958896734348) (lf 918844286085726280) (lf 120958896734348) (lf 120958896734348)) (node (lf 1441187619047702576) (lf 98962489638964) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 972874285662470152) (lf 6912794663) (lf 6912794663)) (node (lf 69826975227967) (lf 134152767570000) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 59926672416781) (lf 12080283700) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 131948912312404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 8560027918612425900046) (lf 132507057823917) (lf 132507057823917)) (lf 3391789))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 918833285130780712) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867061) (lf 1044936279626416164) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171595) (lf 17046986878) (lf 1171595) (lf 1171595)) (node (lf 499763) (lf 8855355984270085161004) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 1130538759688732742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300021) (lf 1153052357631524902) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125905692565637) (lf 139648916504660) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 963870382258569270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 8560181037701221892104) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304359002361) (lf 140753998643318) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 130304812916909) (lf 139650191573046) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 828752501322055700) (lf 62129856897071) (lf 62129856897071)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 963880277192015912) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007711) (lf 1130512369261789222) (lf 1007711) (lf 1007711)) (node (lf 1135043461982863588) (lf 1153030367264423972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 96766553849992) (lf 136352529055784) (lf 96766553849992) (lf 96766553849992)) (node (lf 2056383) (lf 819750793988456494) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 17181925592) (lf 1876069) (lf 1876069)) (node (lf 141303956185305) (lf 1044931877553176624) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 127005338427527) (lf 16643981352) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430052551) (lf 138546787385408) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110461640) (lf 828752500785184780) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3416479) (lf 9076861042636729712710) (lf 3416479) (lf 3416479))) (node (node (lf 61026049777679) (lf 138551887888456) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1130538755527983112) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 738672807629848598) (lf 16040943791) (lf 16040943791)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 91277957943850287122137102) (lf 131955086458956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845455) (lf 1130494775330652172) (lf 16040845455) (lf 16040845455)) (node (lf 9372026984762366017710) (lf 828753600967917590) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 1144024264971190312) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 1130534359494672422) (lf 1810643) (lf 1810643)) (node (lf 1135043461982748852) (lf 1098968476817162276) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 95663954591790) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 140754334580840) (lf 7852630117) (lf 7852630117)) (node (lf 9445854497302812229816) (lf 1062968271127281712) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520135) (lf 8855355999663247949896) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939)) (node (lf 3211529) (lf 1062977062656868432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 16643981408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 138001058480142) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 140751985098774) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217674763) (lf 12214362166) (lf 42334217674763) (lf 42334217674763)) (node (lf 101717107957927) (lf 138546787385384) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 138001864130628) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538391) (lf 1153052357497307172) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117657878806662) (lf 112161125400640) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523358271) (lf 1144009971320225838) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 828752500516749320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14020088513050138345532) (lf 118760410644548) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3154485291) (lf 11677630510) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9298122895628379537484) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 140751985016844) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195173) (lf 1153056760375722092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 810743593928343592) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 1130533258775068692) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 972874287541518372) (lf 16577896691) (lf 16577896691))) (node (node (lf 1679501) (lf 1335392) (lf 1679501) (lf 1679501)) (node (lf 9076626847213796245654) (lf 819749694476828716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556802128) (lf 1130533261996294212) (lf 193520556802128) (lf 193520556802128)) (node (lf 9372063017957968363702) (lf 882796791798988838) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351843) (lf 112163272949836) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 9371909858729212428340) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 101164197216264) (lf 16577847527) (lf 16577847527)) (node (lf 141304358953199) (lf 135254427238518) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 90673421238059478307651596) (lf 138550545711156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1117010363385905238) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1153011674090078222) (lf 139104127590573) (lf 139104127590573)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 3162487) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 963870381587218472) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564376776) (lf 137999715794980) (lf 14564376776) (lf 14564376776)) (node (lf 112434676557187077582389332) (lf 882795692287361060) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 13086752808) (lf 11745222791) (lf 11745222791)) (node (lf 516139) (lf 8855401020266358947884) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 138004547862608) (lf 1876131) (lf 1876131)) (node (lf 141303956299993) (lf 1044936280431722544) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1026919682161262724) (lf 1144050653250650179) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878649893058) (lf 963882476215304256) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807751488355205487591464) (lf 140751984984072) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 1157564759124410608) (lf 1044942872669454404) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 6936768500368374268044) (lf 786496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 882780298318929928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 972874286467776532) (lf 140203907735787) (lf 140203907735787)) (lf 3522881)))) (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 97318524477583) (lf 14362001492) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783528078) (lf 1130512367516958732) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946225) (lf 1153018271696814102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9740205152082650513412) (lf 3506559) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936804533563976614036) (lf 1080976068271767592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 101166881308699) (lf 1827019) (lf 1827019)) (node (lf 66528440377399) (lf 1062968270321975332) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1220629) (lf 107213927120940) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 900815589428756526) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 1108015258960576620) (lf 7852564517) (lf 7852564517)) (node (lf 2056315) (lf 8781695110963702595632) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 11543412780) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 963880277192114248) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 972874285930905612) (lf 16040943819) (lf 16040943819)) (node (lf 3178765) (lf 140753326932048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 26941189365801) (lf 138554572243056) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 138003205963790) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 828753601907441700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887797121270128132100) (lf 548928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091735) (lf 1135043453861691432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 138004280049768) (lf 1826911) (lf 1826911)) (node (lf 140204444672183) (lf 792724799251415078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1543675913) (lf 6442975267) (lf 1543675913) (lf 1543675913)) (node (lf 12819292335) (lf 1135006070465888308) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 1153011673687425032) (lf 7047274567) (lf 7047274567)) (node (lf 9445872513900345131228) (lf 140750643200068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15772000427) (lf 136351119769646) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 9150666036628746534988) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 6125057700878335901710) (lf 132507057873101) (lf 132507057873101)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 131953275027628) (lf 918829986595848232) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610110881991) (lf 1130500273559961622) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 9002803831672416895012) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758734477) (lf 16107724912) (lf 13758734477) (lf 13758734477)) (node (lf 12416630964) (lf 1144008871808335916) (lf 12416630964) (lf 12416630964)) (node (lf 827459) (lf 140754334285892) (lf 827459) (lf 827459)) (node (lf 9372058511608756486326) (lf 1044953871946678310) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1144013269855109172) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 140749837500424) (lf 16577781927) (lf 16577781927)) (node (lf 141304358887615) (lf 1099005864776204392) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 130304007577771) (lf 112162400469046) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 1135039055815114848) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 9076590795872761413646) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3309943) (lf 4765048839) (lf 4765048839)) (node (lf 11363716796102272647188) (lf 5637668904) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16644776136) (lf 1130534359360454692) (lf 16644776136) (lf 16644776136)) (node (lf 139104933028083) (lf 9002893903664964468772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171593) (lf 109964249595944) (lf 1171593) (lf 1171593)) (node (lf 94905178124558540946620442) (lf 1116987273641721900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892515) (lf 17181925456) (lf 1892515) (lf 1892515)) (node (lf 136905775325369) (lf 1107986675215024176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88858040197222780681601030) (lf 524328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 136347495596096) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 1153052355618258952) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304157634800) (lf 140751985475652) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 8707709974640019669132) (lf 17046683712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 137997836746760) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 9076861015148939018260) (lf 16175194343) (lf 16175194343)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 16912449620) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 1130533258238197772) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1062950677196406806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739467) (lf 1335336) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 6443139112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 138000521101360) (lf 2056395) (lf 2056395)) (node (lf 69826975260727) (lf 140751985213476) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 98966046916740) (lf 1080971124496269356) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548469) (lf 963865983540953134) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (node (lf 2089211) (lf 9076861030542101807152) (lf 2089211) (lf 2089211))) (node (node (lf 26940786647049) (lf 136350985551916) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 1135017065582428232) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930667) (lf 118759604977676) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211535) (lf 1099008065946943596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 1130493676355878932) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 972868789983297572) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11610988683) (lf 13690830915) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669463) (lf 7895990184446622285868) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 17181925560) (lf 1827031) (lf 1827031)) (node (lf 140204310421719) (lf 8781442903887011250214) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1548437) (lf 136347495456832) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702576) (lf 8855355988668131672116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719)) (node (lf 9335178535360133824700) (lf 127555697705040) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1417261) (lf 12080119860) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1117010363385823316) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 7305649321597894688782) (lf 130307900154029) (lf 130307900154029)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 1135002771930857512) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1130537656955863062) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415253) (lf 891813892295540772) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1215997189164187654) (lf 16912769148) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16644513974) (lf 918828887621337132) (lf 16644513974) (lf 16644513974)) (node (lf 843811) (lf 1130533262130511942) (lf 843811) (lf 843811)) (node (lf 206716307161204) (lf 1153049059096592422) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88255274414894044026257412) (lf 131954482479188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 9371846809433940754486) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 8560172030501967134728) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881521099733975230) (lf 140753327554668) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318390243469) (lf 131953610063926) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 138004682096667) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007367613317292) (lf 140751985033230) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473723))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025331) (lf 139646432968744) (lf 134702591025331) (lf 134702591025331)) (node (lf 761883) (lf 1130500274633703462) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 8781541981979301953572) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879424137) (lf 13086916648) (lf 11879424137) (lf 11879424137)) (node (lf 2056381) (lf 7379508373079091216430) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 138005085618292) (lf 1990851) (lf 1990851)) (node (lf 136905641238745) (lf 891809488611885104) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120685952352403462) (lf 14362001448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1144031961552699456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803273) (lf 1153003977374351372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3219847) (lf 1044943972181082182) (lf 3219847) (lf 3219847))) (node (node (lf 61026184060967) (lf 13422559304) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 1130533257969762312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 828752501456273430) (lf 16175194287) (lf 16175194287)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 136353804124246) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 140754333827084) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312605488510795824) (lf 1153029266813255702) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 1135024762163740712) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1130534360165761072) (lf 6510321741) (lf 6510321741)) (node (lf 113039213253971786519593014) (lf 9076843009546522525732) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 5838921751) (lf 5838921751)) (node (lf 2072765) (lf 9298122879135705120814) (lf 2072765) (lf 2072765)) (node (lf 15906676901) (lf 1152998479547695112) (lf 15906676901) (lf 15906676901)) (node (lf 68727329366077) (lf 1153055656837546032) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10920688686960707141640) (lf 100067235512366) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535120437257) (lf 963882476215369804) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 118756651696140) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424537) (lf 1153051262549065832) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446957) (lf 900814488306286632) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 1130512368053829652) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153054011731804336) (lf 828759099465662500) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1155205) (lf 1597524) (lf 1155205) (lf 1155205)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 118760409694235) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323383) (lf 118759605190694) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 1116991671688134708) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463)) (node (lf 14093884496544902529118) (lf 17181376592) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 136347495694420) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091597) (lf 8707601871202370748430) (lf 139104396091597) (lf 139104396091597)) (lf 3457325))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 16308920467) (lf 98961684070440) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 1130500274499485732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528305913909) (lf 1062950678135930916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 499755) (lf 9150503889449974857772) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 140754334302278) (lf 1892581) (lf 1892581)) (node (lf 136905775554793) (lf 882806693846089776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229436549) (lf 117658683703382) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 1116992771199860790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 118756383260680) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304359002353) (lf 891820483728162884) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 130304007577741) (lf 13422362688) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625501773) (lf 1130493675550572552) (lf 59929625501773) (lf 59929625501773)) (node (lf 69826572574767) (lf 7231862348601457147924) (lf 69826572574767) (lf 69826572574767)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 109957605818408) (lf 103916265447589) (lf 103916265447589)) (node (lf 778267) (lf 137999850012710) (lf 778267) (lf 778267)) (node (lf 9298276040563618513076) (lf 118758262308900) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1204243) (lf 138551552344104) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 7379517380278345973806) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 1130533264412213352) (lf 7315726437) (lf 7315726437)) (node (lf 141303956185273) (lf 1062946276331094064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 127005875298439) (lf 16912449576) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 139646433230912) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 7231862344203410636812) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3449251) (lf 127557845188688) (lf 3449251) (lf 3449251))) (node (node (lf 91276186993368266130636814) (lf 139651399532616) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 140754333794312) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 972867689532129302) (lf 17114718439) (lf 17114718439)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 548869) (lf 548869)) (node (lf 97318524510375) (lf 136353133035596) (lf 97318524510375) (lf 97318524510375)) (node (lf 130856783528134) (lf 1130500272888872972) (lf 130856783528134) (lf 130856783528134)) (node (lf 1974385) (lf 828759098526138390) (lf 1974385) (lf 1974385))) (node (node (lf 2751537159) (lf 3359103) (lf 2751537159) (lf 2751537159)) (node (lf 134702591025301) (lf 112155823800360) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 1130537658029604902) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 1107975676206120996) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 94568939257900) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 1116988373153087534) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (node (lf 9187586568371679461560) (lf 1071975470382039088) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8486322024707295297670) (lf 11543248940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 9150503904843137646664) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 1153011673955860492) (lf 16040960235) (lf 16040960235)) (node (lf 3227913) (lf 1071984262045827152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 16912449632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1130511268139532302) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 9076861016248450646038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217674757) (lf 13087719478) (lf 42334217674757) (lf 42334217674757)) (node (lf 101717107957911) (lf 139646433230888) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353229) (lf 138001998348358) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538359) (lf 1153055656032239652) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117659959222418) (lf 10939433024) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309039) (lf 819754093865517108) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 738665111048454152) (lf 1892455) (lf 1892455)) (node (lf 114852565098911132447113276) (lf 1044942878038360132) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7181033515) (lf 117659421818926) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 1080976068271931468) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630956) (lf 9076861010750892507148) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 819750793317302312) (lf 132503030849709) (lf 132503030849709)) (node (lf 12617996332616565440534) (lf 1130537656821645332) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 8560081973902582349860) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758734477) (lf 786499) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 7896026213243641315372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1130534361507938372) (lf 843877) (lf 843877)) (node (lf 9372063017957968232630) (lf 118758396526630) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368227) (lf 963882481382768716) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1080962874132398132) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 118759604944904) (lf 16040911047) (lf 16040911047)) (node (lf 141304358953183) (lf 17181638840) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 90673421238059478307602444) (lf 139650057355316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 9298239994716249522262) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 972868788506902542) (lf 130307497500845) (lf 130307497500845)) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3211639) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 100062001020968) (lf 64324987297813) (lf 64324987297813)) (node (lf 16644776150) (lf 138003206144036) (lf 16644776150) (lf 16644776150)) (node (lf 112434676557187077582258228) (lf 972885282657959972) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9597722761) (lf 109955994943523) (lf 9597722761) (lf 9597722761)) (node (lf 516123) (lf 9298122878036193493036) (lf 516123) (lf 516123)) (node (lf 1925351) (lf 138004682096720) (lf 1925351) (lf 1925351)) (node (lf 141303956299961) (lf 1062950678941237296) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8412526040113556504708) (lf 11543085096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 112156629106752) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 1153049057083326472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304291885304) (lf 140750642348100) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8707709976289488486564) (lf 16107044928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 1130511267736879112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194347) (lf 1153018271562596372) (lf 16175194347) (lf 16175194347)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 786516) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783495310) (lf 137998105182220) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856913489) (lf 101165136740374) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490004103) (lf 3539327) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759972) (lf 1117004865827602472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 138001058758704) (lf 2056415) (lf 2056415)) (node (lf 69827109511255) (lf 1071975469576732708) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687637) (lf 94568939520044) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 8855355985369596788782) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (node (lf 1024123) (lf 1153049059767681072) (lf 1024123) (lf 1024123))) (node (node (lf 26940786663433) (lf 117659287601196) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 1135017065582329928) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1153018271025725452) (lf 16040943787) (lf 16040943787)) (node (lf 3195149) (lf 140753863868496) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 139654083887216) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 1130531059349127182) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 7231871364596804927524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1207006484530044938) (lf 1597504) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 135802505339063) (lf 1144050653250650152) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338135) (lf 138004548485228) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440087) (lf 972874287675736102) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 18790662164) (lf 10939531328) (lf 18790662164) (lf 18790662164)) (node (lf 17114325175) (lf 900818887963639860) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 6494001586253917896712) (lf 7047274535) (lf 7047274535)) (node (lf 9445872513900345131196) (lf 1044943977549987910) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 9298239989218691383372) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 6493992582353198022670) (lf 132507057873069) (lf 132507057873069)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 963865983540641832) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130511268676403222) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 9076590807967389319204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 136351858475188) (lf 7527172396562072010796) (lf 136351858475188) (lf 136351858475188)) (node (lf 827427) (lf 138001997496390) (lf 827427) (lf 827427)) (node (lf 2039929) (lf 1062968270456193062) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 1135019269370642508) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 100062001102902) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959)) (node (lf 141304358756543) (lf 140753059119208) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119232770189) (lf 12214501430) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1135043453861691488) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855504637150434525356) (lf 1044936278150021134) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3342711) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764670996) (lf 6442975272) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778333) (lf 1130537657895387172) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 891802891542118436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11879440521) (lf 112155286634531) (lf 11879440521) (lf 11879440521)) (node (lf 1564861) (lf 1135001672419639340) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 138004280311912) (lf 1990891) (lf 1990891)) (node (lf 141303956283625) (lf 140749837828144) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811120685952419553314) (lf 13422362664) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 138546787287104) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 6051171644292049518604) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162371) (lf 9076861041537218084932) (lf 3162371) (lf 3162371))) (node (node (lf 8707709976289488437388) (lf 112163608428616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 118756382826504) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192058031) (lf 1153051256911921172) (lf 132507192058031) (lf 132507192058031)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 131403384971431) (lf 17046683732) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192781) (lf 1130534357749841932) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 1107986673470193686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 131948912214056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967398977738) (lf 138003206242352) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 65428660084791) (lf 8707908128071660404772) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 95663954755630) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 140754334629998) (lf 15638241445) (lf 15638241445)) (node (lf 2056435) (lf 1153051258790969392) (lf 2056435) (lf 2056435))) (node (node (lf 57727649128485) (lf 138550008840236) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 9298276015816687157320) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722712141) (lf 1062950676525318156) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244303) (lf 1108015265201700972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 783720896249823272) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879364) (lf 1130494775867523092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837160) (lf 8560036937906308562980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758472331) (lf 13691805772) (lf 13758472331) (lf 13758472331)) (node (lf 100617327796375) (lf 783720899605282860) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587351) (lf 891820483057057819) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421687) (lf 9076590809066900946982) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1810581) (lf 139648916504640) (lf 1810581) (lf 1810581)) (node (lf 1441187619047702576) (lf 9150503893848021368884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798663) (lf 1153012773199069192) (lf 7986798663) (lf 7986798663)) (node (lf 2089087) (lf 129754720993360) (lf 2089087) (lf 2089087))) (node (node (lf 26941055082509) (lf 109963242962996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258756) (lf 1135024762163740756) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 738668409583337486) (lf 139104396091621) (lf 139104396091621)) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 1144009971319816232) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 140747554906134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 101166076264484) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 148437156880390) (lf 16912449603) (lf 148437156880390) (lf 148437156880390)) (node (lf 16644513972) (lf 7896125292435443646508) (lf 16644513972) (lf 16644513972)) (node (lf 876579) (lf 1130534361642156102) (lf 876579) (lf 876579)) (node (lf 206716307161192) (lf 9076861025044543668262) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99517413499013) (lf 136350381572180) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 918834385984782390) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66528037642281) (lf 891787498379329544) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099197104318) (lf 1099009163311087726) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130304007577765) (lf 136351656640566) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 17181925403) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 9076861011850404134926) (lf 1957999) (lf 1957999)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 918844280247222312) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 138001058676774) (lf 778323) (lf 778323)) (node (lf 136905641205941) (lf 9002902910864219226148) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1450125) (lf 131948911853603) (lf 1450125) (lf 1450125)) (node (lf 1564851) (lf 7896017207143898185774) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 138005219836022) (lf 1990819) (lf 1990819)) (node (lf 136905641238713) (lf 1153030368069730352) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100617059360903) (lf 786472) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 131948912312384) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 6125057699778824273932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293443) (lf 1044953874094161990) (lf 3293443) (lf 3293443))) (node (node (lf 61026184060943) (lf 131954818023496) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 7231862349700968775702) (lf 17114718443) (lf 17114718443)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 138552827412566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271053890756684) (lf 1130493675953225742) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13577312605488242360368) (lf 118757322784790) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624500363) (lf 12080144436) (lf 13624500363) (lf 13624500363)) (node (lf 11437260579116744491030) (lf 1144031961552699432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389402717) (lf 1130537658700693552) (lf 8389402717) (lf 8389402717)) (node (lf 113038991888536552793096246) (lf 1153049058962374692) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 95668450885678) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 828740405888663560) (lf 16443547845) (lf 16443547845)) (node (lf 14020088513050675347548) (lf 1153056756349190192) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10920940888539839889416) (lf 11677466670) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259970569) (lf 112156629172300) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 140746884251660) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473689) (lf 9076870070726705397868) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446953) (lf 918828887084204072) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308438262509764628) (lf 137998642053140) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153054011597586608) (lf 7231916400593078714404) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11610988677) (lf 14362001475) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 7896017206044386557996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818524) (lf 118760410144836) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204310192311) (lf 1044936279760633894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 112155823800355) (lf 319523) (lf 319523)) (node (lf 175926223011888) (lf 1135006070466052148) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577798375) (lf 1153018270757289992) (lf 16577798375) (lf 16577798375)) (node (lf 14093884496544902529086) (lf 127557845844072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 90671650296583557193433100) (lf 12080382004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296242312) (lf 138546787385428) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091565) (lf 8781388847497343172622) (lf 139104396091565) (lf 139104396091565)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 98962489376808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 138001058660388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329300565) (lf 1098979475154960420) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171591) (lf 17047249022) (lf 1171591) (lf 1171591)) (node (lf 499739) (lf 9298077842039919706156) (lf 499739) (lf 499739)) (node (lf 1925349) (lf 14496170011) (lf 1925349) (lf 1925349)) (node (lf 136905775554777) (lf 891813893100847152) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 810742502000967812) (lf 136350381572192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 1144014369366736950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820840) (lf 1044909887320621064) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304358969585) (lf 972886384317087812) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 103915460010125) (lf 13690830912) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 1130494775062216712) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 7305649324896429572116) (lf 69826438324271) (lf 69826438324271)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 1080973869248479272) (lf 103916265447573) (lf 103916265447573)) (node (lf 680011) (lf 138003206160422) (lf 680011) (lf 680011)) (node (lf 1135043461982863540) (lf 1044925280483409956) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1543675923) (lf 139648916504616) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 7896026214343152943150) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 1130534363923857512) (lf 7852597349) (lf 7852597349)) (node (lf 141303956054201) (lf 1071953475720052784) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 819750800901554310) (lf 17046683688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512007) (lf 1144052852273938496) (lf 13490512007) (lf 13490512007)) (node (lf 1117024664621465800) (lf 7305649320498383061004) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3482023) (lf 129756868477008) (lf 3482023) (lf 3482023))) (node (node (lf 91277957943850287122169894) (lf 13690896460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040681615) (lf 1130481581190922252) (lf 16040681615) (lf 16040681615)) (node (lf 140203773452463) (lf 8560027923010472411158) (lf 140203773452463) (lf 140203773452463)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p36527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ca88fc5432045417e82f8e82a21f44648878e870a6e41ba887d10f1c66447c1598e56a23f150c88ec1470309443e0309119221e023288dc08d223300b401a8e650692145488bc3af06d54456018906ea22707cc0b851118fee43ec0b8510f8f161f643fc908aa21b083c80f510b841e060a869d0d30f6907660968de0839707640e58302a2131b3c229846aa20f04741bb510586ba440e7f287f2a2030eec23650ff8022007487ec287022943ee40f87b2a1f31bfc7444eff9dfe1f9a87bc13f02e643540b882991d0e07c487ac5450e8a42542778604a1d743ac04650f389fa158a878d0ed0ac543be84490eda09a20ea875c0311bc204cc86750e983ea05c2873c7290b9a4396277867aa1c71e2c870c7d90ff2422282fc7451d110dce1a1837288bf0d2c1d3905e88bb1174245845ea1bf03846db50dd8c8a147c27c50db88da0dec23350d98a3e418286bc3491f69435614e90b2a1a71f64422855ea1a30e341d185630a023992867c033005e3602866c537088a0dda865c81f0f1143260388092858f152c03a838a858b0b1417b82c6a18f144c37a857ca18b144c37b857ca187018c04a800ea16704fc85950c1808e42fe03a8092a17b1ebc85dc8690f2d42e6228838aa16f00540088122a16b004409250b38a5e01a40b946e18c8a1b8436442978d561ab40934293852e0bc41494fe3896a0dec22b486781023f8a34dc4db0d3620c443c88669fe712e42f88750965b0cc47f94ab995862cb41888ab895870c2c1838309158504ae2448483065e1d52093c12b003a049a858c6ad20411a7629584ff0c86157441d887710ca1a72342c145009a057a33fc3c30811175634284e10cfd17462ea84df0ba142be44087bd90ba1ef2856c52d0ac542ae43b87f1211542a60d28202a14f148c0b350a58c8a428e28f867c85530abc1548302a1430cb415f509f8206049279cc4dd09be181279acf351e72182479b509d8fb2211284dc51b1fad3bfe43b87f12111054609e8039037a054277ec10302291b2e38a87130ecd1b1e36384e90d953bee77e8eff0c123bea84cc147030f15340c350978546222c3e7c8730f9d42562a287450d89424e1a4852306d9424615a845890bf21e442f508f829206ac015506f80c241ba846c01f09f1422e29d908986860dd2108c2110e9a1812843c34300da0dda430c85310c142161298302a1070a5416b5081828e152427c507f905e1e0a835c39720d541f62a4807303051e9604687a520f721e43c25079907e1f1643487c4a0ef158483ac17120e720bc41d47c390ee1f0a835d05b20d60232838d04d100141be1a1837520db02343f8906b90ee1e0a443c88711122022834cc9f0da23282833c6d119d541961d0839517d5418e21b887f101b21cc406506186920ec482fc04906d5417627c87170c92125a82dc343027e1eac3f881730d260dda82cc53d0af1415e09e8fdd02a921ee19183368ef721ec3bd8823097d21c643f86d50efb1df4438505586161c82829c23502d63ac238fc49f0e3d41461a0835a86e30d0c1b8504f8f46413643b87f0a09704f40a847218e1e1c8238fc70f0e3d4126387830f0e41411e1a0850107360d6a822cfeb0f4d410e0e6830288e711cc25f50418e2a12dc35f8754a07f15d431f50158646405281ec7110d1e1cf281dc3110b4a1c92239c33b07d720a441587e287cf0f9c23983ea90b312942ce88588e67129c399503987921c6425c85f70eae0be42c850378e261cc439986450a3213e281ac145008e14841428164a067014c1b34775801e1dd43b950318e2a1a8c3aa848b0c9d40be2608743205b3ebc410479d90e61e72815c3310eb140a628a8364a04f18442948564a04b140c0a85023828e0ac40c25021865e1d4a80fc1470a86060a80ec69f0996158a80dc5130af1406612d8302a02f094c160501586160cea809c0530229404643b883aa01f040c09447598e2a1d62431c349028a0154015484d90ee21323bcc77910c54036803883ca017148c02a8368a013207c3f7500790f21e92802c26105a1400e0828302841701441458114840f082c1038302a003125c17a813a9fff0f0c1f8427984f2148432386829ffb051c0c34ffb8206048a7fcc4ef0cf93fde0d482249feb3f7c2604ff38e2a12e430187569fe3051c2a781869fdf1d6c5bd4fed8fd63fae4348790909321a44244fe98c8a19ea7f3c7130e653f9643c87e89fc7153c0c24fe1909221a43f54811911220423ddc87d0f753f7e7d88822902720ac4094fdd8fde207c3d444c589b613143f347538e2a1d4a7edc7e910f220f27ecc65b061e1c8a7ebc5870b99216e3e4887310fd16060d482208aff15fc26e85808eff1dfc42d4fd58292052c1814fd3835207aa7e8c7130636172439a4fcf8aae187a7e6cfb906713f2e7dc83369f930c4c0f24fc784d63f163ee87c790fa1f1a7e1c34d069e125a7e0c42708913efe1298fbd83520c4c1814fbb8e1e196c19b87211f733ec43ee4afd86460c8457e4fb784a20a8a7dac51f06d520be43b87aa8fcb0cdc3c0c7810fc91dc63b8882f09b51f0642e87c08f7f22243df4fb3820600aa42cc61d0e4a21647d8c87d10f53ebe44488869f5b0c4c0f34fab89b620ec262c877105d0cfe19d833d910e22243ed42d9867e0b6419e44c3898a11bc2614fa986420cf27d3c3c9080d) (ReplayFast.packedGroup 6 0x1e2a893c603205539fe30b8560801b39fc72b9127001942e603f90b8a2cf459c73e400d801a39f2200c401092d00360069167871a11b222ac34b00fe11541c5502f896240ba423c879108d103e1e184968817102c246840e8cd3142c21a8668a2cb39940248092a2c703543c9c8770f2521464348850a2c306ec28383e32261457e3e18240a2bb37840968dfaa25b0114049511b83e605c43d788690f2e035404a915c8fa312e47e146a181c2060a2bbc8890fa20bb2153c38d0125003673f800d054e395c893807b1b6e01d469380811c66016473e83a90aee44b47214577875204fc2a0818f03e6446c3c4881f0f66444c0b685390a6a0a647438e83089e1b1c36485f109c215da153c00d1cfe39bc72b86a1224e03e41538e7ca2bb03cc6c042a780e638cc0378db71c8607cc02c853b027e0ed4153910f02e9456e8308e648d4339fc72b91270d41446607b81ec8d4339f473f800d1cae1a8416a812108cd444e09f818f22251a866938dfb1cfa446435080831cde38cc02c915b031e03c4721515b811a14ec1a1878b0f121f6440f87f90f660ddc08e91208d43349c3508e7ca273455426646a180fa37ec72b8e6f00b21c040968de121fe0b54742870118ca0a641598e870c861a8439b8137026a3a243b587670c5e1cd2870c5110b0e188c2e74791898e4222006c00d1a4e39fc87091390f2145660a38866a28342f406a47ef8d660b123c8c541075a395c86285310afe15f47428e650c0e13ec28883411d02024c0168045008637846c0843507c60d743f787eb103e21a44258791228206ec88251418b5202b42c280952281438673f913921c1441607c8e42a1c339bc0068d271cfe395c8ac91051bf6447c71980930a7601b409f90b701f203b414c8e431b6e07cc8705105a20a45661da8e7ca20b01ac1a18093002e00b40248045008639946f08d8101fe03e40768e431b6e45647198543030a15f486282b309f63a147438435220a43328acc06d027e0d0c04a81f321861dcc43c879501a1455e1a4836a854f14ec0368343054e1ed28aac0d522a742ec3fa51518922123422b514f81da36da8a5c7e910f201b48a547c38f861eaa8a4c49108ad451e1f6836c8a0b0d240278504a1571fdc855869ea28b09fc16b513784fe09cc181513587861032898c5850b5113162c284c4a25b451c2bf50b98a820d2c1d490b8a257083480f512980c2422a87dc343053a43348908865a1f61fda282c3ed06d113362999088801b39fc0069139099a2194719818f1c86141489b84e91cfa063c72185050c6215fc27d83af1cca142c742912d1d1143860ba9043a1c21ed2104c209039a026c0d9450589f6319474085050a0e3a14732914909d2410c73e510f85320b52875c28705a5410e1a483af0afe1a04814867b0c6a0c5c399486589f6150c2bc857d10ca3994283912b1d0121961d78e7c899b44e4266484f8d4613e2266c4cd228a213a15dc6310af10ae615c82bb0605213e737806121d6131c87144cd9d02141c73285311cde3a042838e65099a131c73e806122320ebc046878b054f1f643fc8377088211a2006ce7f221e44e40068511054e150489842a7801a213c737913709ce150c7198e7d031e390c72b82d50c6215fc1d78e65223204fc743853700c20d0c2888c65053221940f8832d02ea1eb43da88790fb21fa43fc835b219a0f346fd85cf054e076c821486590ca3a2286fc8791062136a350c5370686433422287f70d4242ae40f886c90cb319412682d703b607341298303065e1daa427c5110a7e15e43188e43031e395c71982b32239003689c800c8ef31de43f7464190ee2192006c00d1cf914c62a083a522510036320854106963a041d4838b0afa15fc8638451089e139428a8e851bf63a1c732864300ba0d0400681831c66063c8a38e42801b181c0f885f51d06161429885e3109e215c43c87d910621e6426d800d01aa437a320d1391cde01847408e57226a38cc0c78e432156022416a8e7d1d0214f474185850a7e3a1c26e84eb09d214ec09f83430532422c3f987f710f2207c41887e90f66136c0ba81fb1b6e1904732835b07c603ac6c046418c863a1463283af0afe190433d90290c6a0a04399514d850e1a02855ce81226a38cc0c78e431cfa3a0489a90ab1c65452e3f9908aa1574464030834301ee36048a485151cca0f8c1ad90ab0fcd45262bc91478c6a3a2289ac0610686051c2a19023030a37ec1598e87219a1fcc43c87e91cfa0d0c88c812d1bc244d473291178a2a445a89ac35b07c604cc6c0512381aa025407b8d80a21f39fc891910f226a39f28a2c541226d450e2888578a2833a0c2018db6a27f0acc0c2513d868200d41ae51358a820ea489a87011cad44d62889134a277110414c8128a273449c72b51378a2244c289ad12b0aed445e1a49116a26714ec8375131a25615e2897c453201d44b6394867aa25718bc74451239cfe3a0488791231cf944a628a857ca24f1bf4744512583620c0a83dd07b0fd1448e2a0834b07520e2c228844f1bf63a1c02e911b0f161e243ec881f10ae1ecc8918e33027e14e414e8172a24715041a583a90716113c74391231cae1c0454046418c82190c74286f50a261a02891c1470d9e060c2bf81f10c0e17d474185850a62178a887ce6f1cfa443c73f511780a6445a890c13f0a76)) (q (ReplayFast.packedGroup 6 0x41de09f81f50c2241da868d0730ac1410e02483b1219140ae006852d20853ed625b902a9a4f41cc2b1486d8de2119a3d8d0ed0ac1076624884608113349c72b808900c2460473740899a4e00340ec8e5722ea390c63281931c660224040854f0fd245fc6fd812d225102260448e7c8f2f07c406a40899a4e00340ec8e570f623784737852d06860e64044844106ee1fdc40f886d032638cc80e8e871f6a1e5c87f8e850c861a7c14c8e89219f1bfc16a47978f623784693800d22ea390c737852d06860e64044844106ee1fd443487970fee207c43680f11b6e433c0f89122a19f349c00681d91cae064c719901d1d0e3ed40a3818302fe13a426e82990d3e190c7448e850dfe45327dace570d9e460a3d8cd27001a07640c98e33028e395c8ba8e430f6246546fd40898112003469381d9032638cc72b82738562049a044ce7d001a349c0ec81931c663ed403c8db7002200746fd87b11bc239bc1cc852d0686395c8ba8e4318ca43fc74284ff0112407474390cd0da21fcc3fb8879103e1e3c421855d022a04d430382730266081c1268d81036a0254054501d85661bb416a500f828e0acc2a681809f6b37ec0068d2703b2064c7198c6522ea390c72b87b11bc204d43f48549108303c420548318786101a3f4c147030a060c15282068f6304b469346e1828e44fa0eccd27001a07641cf8e65069239f41cc8e6f071a45d472187e900a60dac27d84e509ba146c28f8e811d0a1194220844f08a23a1c6fd852b0dc21b44321869f10d6214c3d888412166157c71986090102442c74147e99cae349c00681d91cfa0e64737838d0fd21144744880b8dfe11aa3f4d15d1a4d1e2621b85839046115643e880a83b3076473e4209820e125a0ecd1751c86349c00681d90412110422784511d0e37ec02e85830dc211543ec878b01ee45ca370c299053a45647194583801a349c10481d9089e3a1c2288dfb1cae45d47218c650d9e1b447448e850b0638cc86a87ad10f21fa40968de1050e11b42ea83a30e5204cc7328e811b02433c1a0850107c60d6a2c1c1470102153c4338183054a081c14082d688ab14ac80e420983b2349c72b91811cae0764693800d22e237ec22a914723223a1c295820900fe00348078299056238cc09f81730f6a1f64422918e88ab07648b88dfb00fe395c1a58d27001a1e143c5878921ce21e43ec881f1c6620c43f488450f6604fc29781730532403c0948de1002a00c422a8e870b06158c86884fb0a020dac73245838696003434686d11d123a142c18e6507463ed22c1c00d068214041ad84db0ac20f342c186070b2e3a0428c916a88ab01fc8078de1001a152c22a86e107463a1473284ff232710d41aec34106b945c672b81d9001a45c4719852f23223a1c86a87b50fb221148a3918f8ac6434427f8e8522fb1be423451719a4e395c0ec91751c8631940a380810a9e219c0c1812d054a081c894c1351bc1439e3c587d9108a395c0ec834b22ea390c0068c65028e02042a7838b10ce060c1d182b3054a083c1038e651d0e3a0c280852b0ac2434430386090d9e1b447408e891d0a14640ed90e6a1e704fc0b941d99a4e003473783430a5a0184894844106ee1fdc3f8881f10ee210c3c181d9215a140473290f322e507666938e6f00c2395c006852d068644a422083770fe221dc3c187f7103e210c3d986cf03b2114c743917d1d0a45dc719813f02e60a641688287041345c46f041d98d9e349c73780611cae00342968343225211041bb87f7103e210c6fd82091d0e45f474282d7050e0762104cdfb0d9e349c73780611cae00342968343225211041bb87f7103e210c3d991751c8631948c78e33027e05cc14c812d1bc20b44143827304fe3a1427f85611d12181c87b876b1d061d2488886091faa0c0c6db8e810b1608228c7d1751c86051c159854d030a060403c820f081544a67379147232638cc8c78d2700c244a43fb881f108646648b95129a252349a8ccc00d215a140473290f3809e43ca15ec34305320af48905197862e0c0a8c7d18f1cdd464e72b91931bf645d47218147232b0ac403e902302fe1524106840aa32746447438e6f1cae349c0308343001a43343fb881f108645f474286f908cd45e68bc90aca22304fc26681fb2221464672b86ed08cd451e3678466a1c714b487142bd8f6a1f6415e43758e8a1b0a15ec7f906e9061e03e8147057a061a879c349001a14b485690f309f6451c740518f9a4e01843c587d9231b1fe4006918b8a5a422280ec84510de40728c4c4c90ac145fe0a3917ea30f038c01551759cfa45d487c8e56a30b153c2a38e331d0643a609f90e8a303017c8c081471c65460e00686d11d0a0a1c16b51759cfa436c8ba518180be01747198dfb22ff0ac4433517b8a0214a43088560a2eb39f4693800d033639bc1cc91751cae1bb437c8e871d0a45ec8be51759a4e39bc030800d073214b41a1819b22ea38cc72b846708820ddc3fb881f0f66443c890517d89fe1b44856517b80c200341cc90ef8a5a43ba8bcc83b10ee1fc41ba51759cae45d46fd917785620b528bac00d1cde14b41a18d2707320184233844106ee1fc443b8783033604b48ba8de0a27f153489f5175826645ce867808ca2e300c40465109a2123a1a8b7cfdb215945b628c858722d71ca42e5509d8f1642742b05169a13a) (q (ReplayFast.packedGroup 6 0x444a15dc511057520e61a490dc906f01b487d483586864332108c62d042120ce09e902490571c3c81d4829896640f2393c70f0e4d055609e815482a704f40a9435786820d5a1acc34106b10d7e1a0835e82eb04fc0ba416d827e05b21bbc34306ed05c609f817082df04fc0b7473f8e221cfa3a0c7110e811cf6388873c903f1c3c7ec47238e1e1c8a1bcc34306f11c9638787248e871c443a147d590561f523ffc82b10511f6641587fe8f4320ac3d0478b8fb21e2a3fbc81f0fed1ff642e87fc8f6f21743db47c990e61f223e9c87d0fa51dbe43e876e8ff721f43fd48079112201a3e5c8890f952076429886a900b21a4402478f90f21e3a214c8770851003e43b800e89b720e426d481b906e136a40cc83509b5205e41984da890320742404807902e12023eac81b09011f4e40c84808853201c21442ed8faa0bb23b7c7d305d9003e3b7800e9bf713bc2e644cd80ce13326f0c06d224136de0a290a69b03051c83e41518a120542632c7151fe523de036908a8e671c4c399486f869240ca433c3492051215e03e90228c9f1c5c32741b3829206ca3a8c7150ea11d5638a87548eaf1c543ab4183828e060a0c0c1470301059e0a2816682cb05140b24161828a05820b1c14502c505fe0a3817e86cf0d241b3436d86920db22c8c7190b211cc638987308e5f1c4c397472d8e261cb21c5c34b0715097e0a5825e88630d3c218415f828a057a39ac7130e690da61a4836886cb0d241b248558972449a422c07d223d1f5e03c912a8f330cbc820477381023fc226cc34920150a062538fd08113019c0368dac80d30bf417c82c0801b02240068e6f0502019c8a7400d811201a400686cf1cfa0eac350400d80d200348bf8e5689af1e4c3f3400d811200341d58e7c801b38cc006914d001a14bc09f834b011201a40388e7d20ea11441c584d7024e151c07782991d06136472146a188a211aa26cc1f50c22434c0b744d7811201a4038834b0716151c741800d0a5e36dc07c80651c86064430890d3230905ce297813f1a4e05ca034c0691cad07be0398147041a060a0f4c1e905e607ba163c487081906162fa863880d302240348073028e37ec00690f71d0e14ac73e86a105020b1c1a5854f10ce0eac0c18299224644b4049838b03e203847218de1005a012402184411b6e061407f8e651b0202541a080d50f2a1e6443c87d90ee6215c43790c309ae13642f1869f1d06156c2fa88f68d4302240348073028e37ec03580631cde36dc2a786a080d337ec0448e3301f2390c87380691b6d1dde304855c88a7120417687d7103501a60068191011201a4297813f223504d609a910a86b717d431e42c79bf602241408e57058e1b3c1ad436b832241da1adc3ab08d90b1e0448281058e3a1c83a800d06b645342958d2721a90d6e044800d05020b1c743852b075601d471981470a9e060c04981f1008603846c08db7012a03543cc87d9108a456a163c3ab0696113c163428181120034737836b05020d6c1c683911cfa399486c8e850da244221adce7d01124414140836b1cae43f46f09075001a39bc29683430112114c74386d11d123a1486c8e65007e1ddc719819120ee416c74188770fce20ec1ad8e7f0ac20f34740860722d91ed62c385ca8eef0a041b58e570d9e45da229d0751cae0a041b586cf001a39bc296808921ee114c15a8e330d8e064483b905e85030dac367800d1cde14b41a180891bf640446f080ff1cae39f414083910ab6399486c8e850da23a1c74490f71c6604fc07680f31b6e360401b90c301f21ddc721881f0f664182140c089220a37ec8088de11cfa41d472b80ff06d61b3c0068e6f0a5a0d0c0448c650f6a38cc85990f7030a1fcc3fb8e8710f2207c368877310aa3a1486c82d71cca0a0401f910b1d0603b40798db71b02430c0fb84d70bc5404689f836b0d9e459c6fd90111c661ed483a8e7c8f6b39bc006819106d61b3c2968343231a1f643da9121023a0ddc3fb881f108640ac744501186d6395c367808921ee460c74347f18a5a44ec80890ac86d739f472b90f9011203e41b545058a3614121b5d15d001a390c0c880891cde441c1c88e6500920d241c690750a5a0d0c234844106d6146c74086170abe20ec43b87f106f1441e044910520ea45740068e6f0a5a0d0c0c891788f5704fc2968343215a20ec43b87ab0fe2441c0b94fbf865a3efa8aec00d1cde0224719807322ba0e341c891648faf20ac3eb510b80e6051c83e8549042e086c885516b84c204528aece33001a39bc2968e5721661fdc40f88431cfa456e7198089010a003483a85630aba3a2437f8185033a1edc42e87e1104e130c16c8b78830b3a2437f8607011201cc0a3800d18ca185c3088e811d0641f42a482170436061415283030e561db2859c08921ee3a1c0068e6f0a5a0d0c1bb90cd088209cc6fd5061801a42cc14c9060a1ef01cc370502b801a14b40c890770ac23a0c303902b21ed44be3ec87b49cff064473f50fd811201140068071020643f474286d11d0e0ad4897513b827e0d0c3d587f102e644ec1bb514d832244fe8918e42a253040c01580c509520f1c1fa512381f20222885c185212b0a9418150758112003427d850122b5409e0c8813f204e07d483a5061811204fc0b881f51d0642542709060a1ff0f0c1fa50e781da02221bac54506e9) (ReplayFast.packedGroup 6 0x1b3c16a47758c3618643098dbb1b7a37146df87750dfa36c26e1cdaf071a0eb41d38dbb1b6614bc0c8861b207a20f47f2819f1aef03cc6b740d781f202241c6800d1aee019c06b8e2b1c6a0ed41d88e371c5e14b430d85012112413441d8d7da28e15723dcc0f31af1035e044838d1aee23dc3fa90bb00ce1ee40f980d68f7303e471e8e450f7239426bbc0f901120e340068d7d1c5638c41d683a71c6e03cc717861b20ee35dc6e0c41d1cca067a6d5c507012a00ec0dd80ad1fda41426bec00d011203e46be8dab0766398c720838d1d0e1e560f980650f2936ae720838d1ce6424c7218e83208220bc41d903d0f5d35f61c683ad074e03cc0328dab1b8214bc0c8861b208239e44178095107640f46be4dc183e601947348d850f2b025401d83db01aa1e543c98fe50f1e200482880ad083a131c11d8e789b5738fc6bc83db012a00ec723819f1b531fac7f580aa8eeb14f428886230af100de7f28067068637746be80ff012a00dc3ba4d7187b2411a5c6ce6508391ebe5c683ab0f5d2e3673883a71ccd27ce1e183ee90170cbc18147b98dfe119a01bc19f006e37723d8c4fd0c2a157207ec341012a067c01d87e7001e03f409247af8762398a2b3d0410c3641aa26ad0890c1e1ec2235c83b209a23da068c64908610226006908b0ace02240398e3301a236ac6da806b012600b40248043008a36cc6b78da907b611ac6dd85430f5e431c6d88dc121ee142c21a8dc306be440c41a446b80d63bfa068c00d2116159c04480731c660344049802d0092010c2a1818303e211ac02280f909aa1ebc86390270f721c042bf857d0a2217d431d47b980c607c40068e531af641846ed8e5f012a10d406a84d706b11ebe2a18e671cb243dc8628de31d263a442228435171913560318e631afe377c72a8095223e431406a8e770f2a10d42858fe506bd11ae6fc8df71ae2019c04a83db01a7430c06a40d1811201cc7198567211600340698063012600b40248043008a034407c837309aa1ebc4058e9f0a5a186c844904d107611ac36786f90aba13fc2808e6c8f5f399c745852d21121fcc7f2819f1b05135672d8d7b1dfe394a1b9ce471c7e3bfc6bc40d180c639cc7318d7f1bbe0d040cf83db012a03fc3f387eb0f26003c7f588e7015a034407c822d1c81067e01d902281a701cc71980930092010c882408981a603e46d787af21ce36d48458dab0ace00340798d6f033e022414c89f2833f0f341ed911b1b65034e3d785530ace422c04291210686019c8538df112de03cc6bb8095033e1ee43d080d30f2a42ec3fa908906e6135408c8775006e04c2853d1210ace03e407990a6a247142c1ae51218f5e439c71880f91c8207cc8458df900c600342b38e5501e635fc04a911f01aa1e4c400841d0c0e39ec37e857e9d0f03cc6bf49f393e604744e547af8ace1ebc6d68dbb01f236bc0c8896e8f5f159c84587af01f203cc743806312de424c8538e371aee14b404a908922271fd485d80d2a16710742b083cd22251ebe2b3908b001a01d481d838b0a4e024c01680490086011407c87af12de4444890880b0c7a42cc81589f6a167018c7238e2b1c7e35e46ec813f0682025481180ff216544867228dff9d16064471a47af9bfe37c43d781911be538060f981708f5f37fc6f88e0100ca07ec30781710f5e20bc428883b2312178a2b3c4650acd395e29d81f31cad447e1e683db1cc6446e024851506d143e637d90f89d0714bc29d8e729cf307cc7414567801a159c73c8db88acf159c0248e8180e6024a73cc00d0ace422c72c911b1d0237f428a806301f203cc7228d83012a448473c8e351d2614ec0f9844501aa454c1bc4e798a2a44840318e3103e6447c73c829d1cad448629f86eb0af9447e29385390afa1bac73c511b8ace42fe02490bea22713ec1b44e879be201946fc8dff1be6064474351119cb638b40c88e3ca21710d45c05109807614b4811910306ed3bfe01d90230a5a3bfa883c0731cf944166b88dff1bf237dc296806700763bfc8114e65900a1faa2b3ce6500ea2224733839b1d1515962b384c70ac943f6721841ca1f7146c87f50f98c6a15fa873c075111143761e380a0a1a7318c24b417585fa0b22044c0891b5a40a447b853b0fea1fe4402912f083a08d40ba50cd87b64142861c79521763f943fa87918f22414285ec61b0c1e36bc73e8dbea167003c3f350a780ce23dc3fa90bb01a6035c04a81f31af1424e7398e3103223902845d0c9002a41f60388124a0ef35dc1ed8e2ea0eb3f6c81e506ba0e640f2830ce5307b635ea82fd03d0a0200fc41e8fe506b9416e1e5840ca08301940f9852f02e140f62808560a077151c1c55033a0e21082815c61b0c263a62814c8f710cb21946f050278df611aa812c1f3012a14ec741502387b6411a73fce7f11ed404628d8368a017186c30c8e969fe7122c24884089fe30cb41604fd9879600aa7e8c51522ad3a26059802a9d0f23dc29d81f31cfd3a1614c86cc9d07035485e81709d0339c41ca8e8a9cff1fe489781709cfb083c737c54903053996738838f1ccd21f6241887c9caf45040ba4e439c82186c7394e338a9e0e2a444c541071521f6243840890f314e483548598e1e21621b5c52f06d521de297902690e714cc888486b80aa424a34ec6d10d3921a638c849690bb18348b0485380be)))) (q (q (ReplayFast.packedGroup 6 0xac40bf81f1041a375c04a9138a04703fc0968d689dff03fc6b48f5303263b5c8bf812d1c4d395e8c98fa0810f3e7c72b8da71dfe021a13fc0ff1ad23e5c380827f1fdb3a0c7bd4eff81fe022c6b4427f81fe35a42988f6f040f0e747c5408781fe35a46878087040e3e6c77f8ea10316065476b8f151ea6150c3eb88451bae389c04a812d1bda3e5c38082d704fe1fa40408f7b2226133277fc0ff1ad2343c28b816502c60c4c74e8e271fda3b5c0c78f531e2a072477f4fed80fa36ea77fce9d1c4e343c1388303055a3e5c38082d49d3b03fc6b4812d1ea60a0c6f6420781fe35a40178d0f0326066c0cc8ed71ea63c547508207010201f403c8f7b1c4e375c0968095099a37b43f982830f1e057c0da80a8840f074c3f484dd02ca058c13881c9040e0c0c155817e83a7074c13e815e9d370e941b44e998dfa3e9274bc54f03053a4e0b2816304fa3a460e483029caf03fc6b48e571d1f3a840ca80f71e293a1e07f8d691d070e5c7c54e5781fe35a47a98e571dae064c0c78f151f3607547184e5781fe35a46878e751cae3c5273ac1df03aa058c34284dd09be09c43f48207003606040d982ab0605395e0cd8f9b0a2e21140b28e27050637f60968dec83bf09f40ef40ff81e603fa3cac61b072a158207fcf8b1b4e3e5c07c8f1501fe1e546fe8093071a0eac1d883b51ef63dbc7cd861b0a5a034a6fec0ff1b4e03e478a8049008e3dbc75081e9036e39d23cac0f91e2a016403a807300de3dec76b90251bad03fe07c8f151b4e3e5c7a980ff00920ec4049805900ea01cc0378f7b1dae375c0c880951f36395c380910e81ff03e478a8da71bfa389c7b7834100760f6c74180ed1bae025403180ff00ea01cc7bd8ed7071e1e5207fcdfd1c4e369c07c8f15225a024c6f6804701fe3a8409e81b7001e1e340564e839f2e03e478a838d07560ed47bd8f9b00d6186c3c84dfd9b4e3e5c07c8f1520863dbc6fe838d076a3e2c7cd83db033e186c5c64e77900a10726fecda71f2e410c7b780f91e2a43240238ea103d237f40db8f8b1ceb0f6c1f98a3e9ce70f6c53b4e71a0a23f6c2b04e6d807206dc8254e6b8266369a734c52102c9399e129832d0585398e12090790ac9397e241845a9ca7011c0494e4386263f4a71bc0c707e50a9e02382a69c63145c0b14e2fa00e20f42b04dfd832e06247cd8df19dae37764228f5283bf077c0af4dbb8a86145c6dcd11d030605947df81629b6b148c0b24db385f207aa6c2c52302c536060ea81629aff054c7504d7d836a0754750818d106535de023815e9adf12d489a4851a22e3dba3e6d14b06b91e5e020916b02a5159e29785668bc73fb405643f98a5e064c0b842638f0a1e0c803882f02a6412c0b890f3061a098c0d283270ede1f3415143f387e6121c1fc44d78a7601b40fa8e7e899f153c07081828993170431c43738a0245bc0cf421d9ffe0f0c2418406826b14b41ca90890fea4134402883b2165035e10e8e6e81a741d40cf40898cda13e201bc0371b7200dc04483b11b660ed46dd800d01ae0e3403980f31ade0f6c0cf87eb100a42f420e403781ae00dc03980f30a86060c0f8808907660ed41c6800d026a019c7338d83012a0f6c01d80d2826b00dc04485531aed00de06b8089071a178c1b7806709ae43dc07980371d3a361429b809521121fd485d80d503e236042054037801a178c0338089071a14b4844904d10761fd442890bb0fe6135c06b80f306de09cc6ee83b1220a1e5c6bf83731afa14b407984c9099e14046da8c61006e04d4735479781e603e43cb4ddd80ce0e3429690890fea42ec07980f91c8a360c04a8de301aa3a3c0f88d808f2f186c6ed8d791b0202543cb44d7801a35fc044838d0bc637741d88df11cd2019c26b8df701e636126fbc03b07b61e42436c4bf0fa6208a3c8c41d100620047f2904d0f21135e0068d7f01120e3406b80730bc637741d88df11c8e39a4033902b0a923a7c07981831b0a07c404a803b07b6035426b90510a1621b474d4df180ce14b484487f5100a37c46fb841c9bf313246da4df781e641826f8c61b1c790fb61f6836c9bbb37747454de380ce13340fb91549bbf040c8094ddd8bc6022403380d700e60e3429690890fea42ec6ee854901e6060c0f880d5012a35ea6eec36f0815376e30d860f1c9535fe2f1836f01ae01cc73e840a8f5f094c14647758a9a060a2f1c0d701120e3400685e307561ebc6bb80f31afe067c1ed87eb100a1dd487e4da982660a4a3bac0731cfa03d473a8d7f0c1e1dd22f1ce710112003406b85e300e603cc2a7917f030607c43d78d771b0637f404a819f00c6458c3f345e39caa035c8ac80730a9e060c19681f101120e9c1a580f9028e0e34006809101e636a46348e691c8e361401d83db1b563a5c2f183fb042e180c2fa80a1005609641818e9f0e561da22f1ce992056107440188011fca213482884c9098e178a6d4c089071a00346d4861b1ca641846e08d7a9b5338fc6bc8095033e00ec1ed8da89b8706c427c4dbf891612442064dbd907a15726dac1f70bc536b627385ca8133163c04c81b29aef35dc73983b51ce135de1d583ad1d151dd60cf83db1719035e06b8dad001a022407c8dc31b6a36bc1c687751b7a36ec1d98db311ee1fd4402841d07b635da6dec38d0eea064447b9029209a0a6441d85651b62) (ReplayFast.packedGroup 6 0x147c1b641df8a0639b20e7cdd703963c5404381cf1f3618a47d241cf81fe35a40cd8607010e152402d8d0f1ea6073c0c09159223a086c10b8f7b003a004473a8ea103be0c0c138825f09c205920e7cf5301fe35a40cd8607010e17d40e745e38f8a09020efc0ff1ad2016c73a8ea103be178c6d34e758a5a0e6473a41cf854a0aac043854901fe35a402d8183003600440408f7b073214b40e78ea11ceb00cc1acc5032051073e68783590bc6369c0ef81ce8bc714b407f8d69073241e21acc15f02c609f426f81d383660c0a0e5c0870a92375c07f8d691a1e083c1ac81830302006c00881cb0c563e6c0cc8f531d420aac15281d30606072426ac58f0365072e043820f0a92060c0408f7b030203fc6b48d0f09aa137c302832f1d223e6c73a85170a2a3a847b780331ea60a9412681b503963e2c6d383db012a178c8494e91810e083c2a481830022060407f8d691a1e06647a98ea1054a074c748824c89ab021c1078549030600440c080ff1ad2343c26a8f9b03323d4c75082ab054a3a4a26acf9f010d0d66043820f0a92375c1ac8f9b221a18ac0408f7b1cea13543c290071d363e7e81390589d37021c31580ff1ad213ec28b8ea10066412c0da824c9ceb03fc6b4838d072641ac2bd43599bae03fc6b48359109a135607f8d6900b6443c6d384d51d4200cc04644d59a1e013426a435981fe35a46eb805b06b137e623186808faf13bc26f868086b303fc6b48783209a021c1078549030602047bd83992315021e7cf808706b23e6c74d8df91d421f5c28185291ce91f5e86b8e271d361f5c6d38f9f06b23e6c294808701fe35a442190cb21f9444e28185290c2238bc736510f805e016c046510382060a0c08a4df986b23e6c7cf8df9221e432c4218e9b1f3e0d647cd8529010e40f42b08f6f09f613fc02a9102a21f435c7138e9b0fae369c7cf83591f3614a404380ff1ad243f687e805900be018476b8f7b1f16183c0698f6f1f2e11441d18e32a1fb3a6c07f8d690fae369c01780870119435e74d80ff1ad21f5c6d3802f010e01740468f5321ae3a841ac8f9b0f0a3f943eb8da71f16067c7b7805501fe35a47cf80871d36017483084ff1f4213ec87e510580a20a2c73450e98a4643a2881cf531f4243f61428164a1d301548ab50d781fe35a402e8e9b0fae369c7cf83591f36021c28190611f154336421909da1960232830c02f0a52183c814d09d01193a6e1ac8f9b10a303fc4268d68889b113422584968faf0d647cd80ff1ad21f5c426c3a11f151f5e1ac8f9b0fae3a842818f9f0a52021c428884d2196210c73ac5611bf3183c7c5485181fe35a402d80e91bad2136428808701fe02346b447d790a2021c07f8d6901d2375c02d808d01d2375c7cf83591f3614a4043878321961f5c42688431e2a18446fc85608faf03fc6b4805b009a0d647cd8f9f0f0620bc3eb8ed71b7707ec1fc41cf839e0c0a428c0ff1ad200c40998dec8faf343c26ace751ea5100629484d486b303fc6b484011ef63a0c7cf84011ef60d6478a80870fae135c76b47d790a23dbc7cf84011ef614cc07f8d690fae021c68780791b763a84019906e9b7701546dd4df180a6435a428cf9f08023dec29980ff1ad2021c01a906e880303fc6b4840100ba017c6f88e26880341847c580ff1ad22144200802d006600d47508f6f0a2e0e948ab485181fe35a41ce88511f2d10061ac8f151f3e3e2c309808701fe35a404687850f0e3f9440284012052369a200c40100a2014c75090931edd100620e83cd07b63dbc28a8e9a87fb0ff420050c38a6a43a2814c0e90faf0d6478a8f9f01fe35a46eb805b03ee40a43c980d5012a369c0998dd71ea603fc6b48f9f06b23c54814882f0fae3b5c4229024a0533d4c85e80ff1ad2016c043878320520232103c0ff040e35a285ec0ff1ad200b401980311d4237b4859c517214f0a0c0b247d78a6a214a3e6c50f20a10d667cb83590f9a3a847c5838d01fe35a407b8da7005e1f5c0438f9f011a1e147f29093217a3dba849c50f21991f3607f8d6901ee369c043902921263e2c8538f6f20521f3428b80ff1ad203dc6d3802f0fae021c1ed808d0f0a092c7f2857920a2142c7d286ef1f41429e81487cd0a2e03dc6d380871f3e03fc6b490a7216642f61d28f7b217714cc83c50b3849615ea853d02901ee369c04380ff1ad2424e29385411ef641e6017906ea0ef0f142c847e98a8215ea3e6c51702c600443e687e91dad41d612982c28f9b145c0b180511bda01547b7816101fe35a407b8da7005e3d4c13f82851bba3e847bd850b086a1f323ebc0ff1ad2017c02d8ed70fae375a835c5151edd41866ee8deca05714d402f81fb011a3bfe83f81709d1f14cc8374359a1f23e92043cf9f01fe35a40438eff1f3640a41ac8da7009a3a3a814c27f1ea5409e7cb87011ea50d6677f8f9b01fe35a41ac8f15031e065476b8f531d42211402890259bfa389a1acceff1f3600b400880ff1ad21fa476b818b1d423d4c02a80511ede37b46ee8f7b1f160f6c47b87f31f2e3f94380835905ae10d41428fa0a047150438083a90af9377607f8d69025a389c85c8f968fd3150c07f8d691a1e3774713812d1ea637b47cb87e90e02451277fc01101fe35a40c9819b03323b5c7a98f151d420154028804d1ede37b46d3839f1dfe3dec03090231c4e)) (q (ReplayFast.packedGroup 6 0x16ec2d784f89cd712cc7354fb3864a1d027d2c30f0cc61c8a3ecc7d90891221e213868f0876221c3a04f97817e3e5a7d0c1a9048a0384301833104493e6e2ee87429f2f02d40154f8b84a60a427bdc48d07e93dbe1f88f538a36455a78acfcb0e45204e25186d510261c8a76bc59d1d630cdc750cfb90e491f063e083e490b70c3c42d87229d3b06043b985fd08153a662a481809d0f3ebc3a14e8383163ac243ac78110e939ae34787409caf14740b24e278cba1b526fec38709f137b603c802a9bbb1ffc25d4dd78b82031c0f54da7850e17526bfc07f1ff535f685781c090b7216c1354d6985fa079a686c4a30cb21c8a685c6d511171df444548538d321d02151c11d054521463488740909b150c0c048138efa21fa3ecc81311191f063ec88828f6714840b047ab90fe1df436c47a983ca06b42e5478f80a2057a263c1170d0e0b0a229c51702c10bb60b0815f09ba00440c142bd8a1e39b215bc51704ff011c0b14263875a439a10dc0771f65072e340867b04a6465a0b6c42708a503fe082825e81fb14bc02f83f902da43ca043c0fd010e100c07f416d84a20c9c10187c105d903fe7bd808701fa035c76b853b043603fc6b481cb1d4200cc0b6421b81fa021c2018e871ef5072e07e808701fe35a40e584031fd9072e04380fd0396100c7bd41cb81fe35a40e58ded0062021c07e80d71dae14ec0b6c16d20dd081e21a91228397072c7cd805121663d4a0e5cf53010e03f406b8ed70a7603fc6b4816d03960a0c88a8dec8397086c71381cb1bda389c04380fd01ae3b5c29d80ff1ad2017c0b6820702ca0af485b420781fe35a4018914b056d072e0e580ff1ad2021c07e80d71dae017c0b680510206059427d82070fe1086e07f8d69010e03f406b8ed700be05b40968ded00a2086a0e5c0ff1ad2021c07e80d71dae017c0b6801100f601dc7bd8e2703963e6c1cc8f531d3a086e0b284fb0f56081e36782d6839703f403b8e270022145c74e816482db03f404380ff1ad2035c76b818b02da3a8206bc07901ad05b604380ff1ad2064c0c78f531f363c5428b821a81fb03fc6b481cb1dae03f40b6818b04fe0144750416d9ea6081c07f8d691bae016c1318f6f006a023486588430f0620bc0e58ed702da43cc14c84c71f3614042b186cf05a23d4c10380ff1ad2375c02d82631ede00d40468785200e03f413082831afd131e0e58ed701fe35a46eb805b040e098c7b78035011a1e0c417816d21e60a647a98785200e03f46878e991d420b4c287826102a505b67a9820701fe35a46eb805b04c63dbc01a808d0f0a401c07e81cb1dae131c2978f9b1a1e3a840a9826102da3a64169416d898e03fc6b482631ede00d41038dd700b602343c290071ea603f40e58ed70a5e3e6c6878ea1209606d43c1882f010e0a640b681f103e63c54315824c840f098c1038f6e84ff03f40e58ed701fe35a40c581931d423d4c8598f9a84c7098c6d3813301f9098e1318f9b01fa014c3d481cb1dae03fc6b481931bae0254017805b06ce0f343c7878504fd1e3e07f8d69005e1e3c05547a983963b5c07f8d6904c63e6c0c98dd7071a443c3c1904d1f2e0e8c6fe42638f5203f607e8f52839f01340b140fd9bda03f47cb4129a00a054a07ec0ff1ad204b46eb81cf1f361ecc78a80ff1ad200c402d81cb1dae064c428808d0f0620bc09f852f21e644547bd8f8b010e0a643c290071fca342c6868e2700fe1144094903b002a0e8c7b780fd0a020d746d38263086a35f47508fa10a42058a3d9c1cb1dae03fc6b481930062375c02d90410f66432c13fc84d0119073e07f8d690062072c76b8dd700b6073c750818b1bba3dec29d827f1e2a38043d990cb1d06023213fc0ff1ad237747bd81cb1dae073c750818b0062375c02d8e87011a09fc043862b0f0641340e58ed710a637f647b8f7a90a73e5c38083a90afd073e0438517039e3c5410dc62b1cad073e28b80870a7a03fc6b4803103963b5c6eb805b031e37747bd8f970a761c04429857d0f660e3484e41cb81fe35a410d8f9b1ea621147138dfd04363e6c7a981cb1e2a03fc6b48d0f1d4206540e74d0f80a242ca3d4d1171f2d073e10d8f9b1ea642f40e780ff1ad2375c02d8d0f0f52432c046838d1d3215fa687c087039e086c7cd8f531a1e3e8428681cb1e2a39b47354f9f809a03ea72bce9920b1343e28986f720b11e5e323825e856f13ec29185211cae3dba10dc0870a92086c42b8f52843703fc6b4902510a203fc6b481cb1e2a066c6eb80870a92016c6878f9f00fa040c0c1911d0436085c15b8303204e3a8401985031f4a02343c290070f2e054c7b782612025409e02882890632057a7cfc85101fe35a46eb81cb1e2a016c7138f9f204e41ac0168033006a3a846da8f6ea0d703fc6b48dd700b6072c78a8851033602343c2900720d63a840ef8e6aa0d7214407f8d691bae016c0e58f151c4e3e7c81380870a9201440af8115063200740c181331fa5409e7d084ff01fe35a40cd826120f21e14803906b02a6409a835c0ff20d635a283cc0ff1ad20234835c033204f3a747504f9f9f3e0a1c7a94f9f9bae072c78a91051d423e947cf81149f4b03fc6b4819b0096014c6d38f6f03be0e7c3d490cb221d3e7e0438549003a04140c1911d04360b0c14382d70de63e9274dc04f06cd3a4e1d191569d23) (q (ReplayFast.packedGroup 6 0x40c612b866f20613ed63558fb4a4db0f242c8526b84aa00aa934c6770e05499e1898fbd1faa095c27c52658cb21b52931c4a9027549868918294a47b1af491e511d84424474112525f878a0f1c0d94dc39faa370c181525d8642274a92cc32324b1447603c911ca04b17c425c832f204a1d6292dc13303d149661908b00a4af095c181525586920d2c1db525389c213743645251a4560a52927c3031faa06b427c51cb869a472a926c15903d1492e7e1908ea493013c1b646498c9213e2923c07302fd491604d81b2a48709c418152418946167c392523f8bfe13e291ec6b709f148ee3af8b2ca4731ab442a52378f020ce26c0c04d1b0144862ce9120a46b06a47d652339b0a058c02383bea463175c0ff522f86fe102a916c4f9245205e4160522b85fa07b2914c6a70d6213e2913c5e70bda13e2912c4b50819488e1bd845c8bd317a42f784f8a2eb12a48ba4df7871e37da817c711205d47c61ca91f0a3cf18cc8f351d98a5e47628c9c30b2325488624d843a88030e542004373872a0dca3cac52d0f29034e1cd80d28acf0e6c2b35109872a44227bac51f1ee93e6e1958f9aa1f70f0c87d521f895e3f023bbc5290eed47d627f91f4a3e714348f951b38a8646ca6ebc24b1bad444e0cb91129ceb066473a44cf8102133a6ddc05f1b7538060328e0088530d1c21448538652214a6f6c3171bd9480e25c92028f9b01043e650d78956435a0b0c52102c13e962518fa4840f00fc103521d80e2427a749c0531d25410628b8164906b064482042bb8a860aea035c06b10693eee1858fbaa0933f2c824479784f61e5a90dc51f23ed361602a8d84a2df12ac8b74e33810238ca6dbc0551b6d4866389831d0e6a170c2d88497085613e290bc49d082e1302429c4b310a5485635386b12329454e25983250d1e454c16c4f7586ca12a47ba5213896212fa87dd0fb07e148467fa920f8eda2cb2906c31301863efc244813aa417304424b429b9f5e1d0c39f847d053615da904c4bf240f40b43a04ded8cea1cba04bc221044a025c6f64d69862635a4147520586163432901c5fd0d521d42900c079213147fe0298f52a3fb164c31d51fb866217cc3a9484f8d52213a8fcc0470f0d1e5e082879687f3017c1fc51f780a60db23bbc4fd0eed47d629586d10ac547ce1338152a3e301b420051e99fca47a2868d0d102e1349e69381709fbb143c7ee4e7f80da39fa7eec0411fb921ce0368872a3df0104287904aa11b00848464fdda0a23f748254e7f8a7639fa8f6c0e908190fb628d804f07d947ae02f836aa26700bc89951e98a024142891c04d2245472628886fd2391479e3948764a3cb460c148477980aa1e1a334c7790cd1478e31885432369448e28e81e302c51fa631885110fd11e1e0eb9122815702ac7f58786a3c315048d0c5152341477e28780410f4b1e9482551dd819e10228edc18b011939967329050a3b313f40c98560a3af15747ed819e9d2f020474b51d58fba0cd2830c3a10a06066483051d38f7a1f828e8c0df01f542ee1cb90baa2bf07d48af90c2a39f1aac22b43798a760de215ec0410a1e473c15e4e7980ca39e28e7cfdd20a147360ef85e38bc61e9a8e5c34b080d47263178578a38f1d6c39851c58bea08828e1c1f3146d47060768408a37f03b410f5133831e44ca8dec0e101f546ee309841ca37319b432751b783ca17428dac5110af53fe67fc85cca3671bdc2bc516780a2459a73ac0611ce946c6036836a9bc702546f141df832e077a8d7c06106ed46b62c39080a357055c0f251a9886a099c52e51a7833e1fac40283db073610728d2c4e70ba5468e02e808ca3430ebc380857c815b0254056502980c2185c27e819b073214b4814519f880603ea8ced07b011936ae1f18daa9097212c8049050a3370384112519983ee09023e1c1f50a6a017c12087c302e1465e22782c288230d2c208507fa0fe0232717c1971c5e20ca0b0c28502c146562d685b909f1464e24f91919f9a1c9286bc76121ad463e3b0831d095645bc7f3866d23091f3e3e787de8b1b1c642c68496a31b11b422e51678516459a8c4c1af044946162db85ab09f1460e338867909f146062588851205a12fa8bcc4af09622dd2340c4e909ba1a02428c32910a145de1e18f7507dd45d609d8df107e53dd628f8df122ae0b76065813a838f1244246845a8387071c16e81c283b312d40ec84109ecb12c44f64d5f9eca357c1c98f74a2e7037c1c4840aa2e30b5c161516f863a1cc28b6c427087545ae25590d6a2b70c24117915aa2cf14840b351658c06088a113c6ab096e1d52111c22705f2088a8b1c0e10bea092411251618ebe1aac6324ff58d562152415c49d1fea20aa8aec22d22b706940e251558be64552240c781090145561988756a2a70cf43a04b8f8cb619745c7514f8a9a06028a6c49f103d451e216810aa28b0e2433f514180f205fa89fd159081541e683c887ea2771dfc3104eeb9dce1ca47755139861a44ae0a7826ea24f0f2c05051238a3a058a890c4a50e49447e28e8160a2371ab43aa51158bba1cfa886c49b097543f6290851d0e6921462588850a1cf069411881c4a1af0c747f350bd894a20aa859c75f0be642c2857c5f501c21032850c10d0871427633a8730a12711dc21d5079901a10ea835c3cb01b60282813c1772141409635b86bd1fdb) (ReplayFast.packedGroup 6 0x4f36064813aa7171eec3b78265038149be23a87249faf3f5c2c393b29757094442d8b6a95d72bac5d58aef0b422f32575caeb0b3a49ba575d38b15d51f3e128832125b61f3c15053cb863619b439853c986360c0a9e3c1e50b0e4f1628e85caa7870cbc25c864d0bee1d629e0c6ad0eb14efe32c8b3a8c8f191c33e53bd8cba2efa326c4b909f248f42fe875884bf1934216825ea7770434134537b84b60b02163c483058d2d6e192937a885f10bc327466b8cd62d6a42dc6630946043c42d53b9860e4ec29dbc37b07794ed61879120a76713743025097823a425a9d8c32506714ebe3ed8faf1cd52d7e190832516bd4eb642785c3894e170a9d5c5d704514b5e32286c48b87170c396c6730e591cce19792d68113129c39987310b62170c04453a98cba09aa9d3c54109f14e9625385bd21fd49de213843889ab0cbc93b42198432135284bc3290d32425c4294ff98a323fe29d1c1e52743147410242e584b20c0a102c04702c9080610282e504014e7e28b81e8a73b3e945714db580aa36d29cdc5130cf92f160f581e7009a39a2025c04d00960a32335c6910d322f12333c6af070e1542265c66b0996199a9ccc309038148fe2fc923ea4c304cc9304d0b8d22342a0e2c30903894e5e18b93550e694e561488051051d4e4e099912305254e46099935ea71f15ac1be83ba8f57155c3d58d0ca71b17d489a47ab8cb21eaa9c5c5a5174d4e261e18603081902ee05d90dca70f145c2898292a70b047450c53838bea088a89fd13f04454e0627784e70d914dfe28c85cc82bb044c0ae8292a6fb1534364537ba5661d0a9bcc149028e08829b6c0e526d94dde7738e3d037a362a9bac28d26ba058a9b9c51d0b99449612986770cde48b2300c719224917ee2fd860109f14dc6288857926df139c2e6536d844646240bb802aa4af1c5c92b51c7862e19d48e344d5813613529b5c6750eb645ba9b4c6530ee10b76254831505b90a8e34982a2a6cf10b424b536589e200aa9b1c309067548c60b49230a6c305140a5828e9bfb103420583c91bf94d7e9ae81cf0519446e197911aa6bb0a342908290a6b711b47a35359851e0c0c0a681a303814d5e41e855ea6ab0a3c28e8910a6a70c44686535186a610dc9a7c47f07c94d3692f8302a697129c2de8734a6933b84774860f1dc907fe19587bf03fd4d1e192833aa68b01dc09141f9864e3ebc3e581f90aed06fe0d281bea6871ab4161534187b21f3299fc5550c414cf633b866f244d4cee74b840aa673152c3625337870e101a94bc16b252d4c9624a809d0792074a986c117025d3a0e29e930c9a7b17dc9924d2f9a5e391c7418d3c9a5f34bc0c981991c554cd618981e9051604ea999c31305164cc60f1813aa22b0c9c88a532f850e04ea996cd3f1d72062c7285315862609c498a4d2f9a460634697532b86da21ac02781e4a5df0c4c0ab92eea5ef0c4c0ab92f6a6531524302532789721d5c3aa85f724794c962fe9182a647150c2bc53218336063c75f531f86fa102a98ec42b0d4a19bc938531b9fda4c6693684f896bb180c1144b5b96ba1a3c5ad4d578722355a6b3cd371a7e06446b3531788da3c226f3cd3f1bce04b4706531583a20c0a989cfaf10a54c46314840aa61f01c4091530d8a7e1d62985c37b261312d4203530785fa0792982c67b05294b7696e8d36a60714fc3625301865639aa13bc27706054bfe189815702260a3297ec16b1a614bee12986ad05814be62ce8b66a5ef010c0f252f5871a158a2ffc3310bfd4bce1a88438a5e312cc7cd52ef81920792976c5f125354bae25a832f0d7e4b52974c32f25394b9e74c92dea5cb01f40ec52e3819a4b8625490fea5bf1dcc8a0840aa5bb34b40c68d66a597094c14d8fbf0e2e4b2a96dc32106714b661858722a5af1afc3ac52d58be21d62969c67525a31d848b752cf88fa1d02966c5bf0ec237b288ac691222907e60fc873ea597094c7df832d0e3248b2964c31324560a32933c575077917fe2ff85f924cd4b1e3ad86ad02561cc2962c5c103d1456e8ad83090f764752961c37d07714b0639a9183036249b295fc3c90bee164295ec37b07714aee7e19036a5733aac4268ee4a53b17c494e52b7897244d295ac5bd0e650e961d2840aa56748dc44752b186f6102a957c35307cd4ab60a5926aa55705e42c04f2387c63c8a7bdc4831ef54aa638c81ad06050a6e18981590cee0a3a0ffc29b03fd4a9e2eb8638a54b0bdc1778290a4ef1ab493b52a3834a0702931c0cd24c54a86095813aa53f19bc148529d89721d5a94dc75f216148e63af8c6483f30bac0fc82a0a41f48e490751879f621c92072c0e5230d3ef612a8fbca53315cc33b87069027196440942dd82260b7294bcdc922823aaa74ed1411d394a5632186d10cd14a4e33d828ea52307b431981e4a51f0c4c2dd815903d94a3603e8182a51719ec1484fe19fc216a2944c111022600aa943c32f04a615d43af903121621ab493487990bca17ac16082c3211a42040148124a50b120c09d52838ae218e2940c43520bd49fe19189a8a4fb0c4c17e827703c9488e2319222a4f70474097527982d63aaa93bc4b90ea949d608e8e189b870bf41798dc2a4e70bf4179828e88230d34208527184ae193a334c669040d2446147829100a2058a487c90f122213e23d0c12f0f421f8a937c59f15b1))))) (q (q (q (ReplayFast.packedGroup 6 0x3a726c6cf031b1a34ec7228eaf1df23c1c02f9060a49f0c4c92754139f624b62a05cab31e063abc77c8d3b0742502aa08c2ef0eb13c8e7918f36a81f3dcc7be83991ab93a7625c8e9d0eea0cbc3ac5149a292101aa06c51b06c9502e0c9896ea493146c9245409808a0a529bdc32f0d6e4dea921c3e3159d09f613e924290171c54129880aa6db4db4a04818d033234c2a04cd25032638b29b6ce5b1d7e062c6a4535fa6be4db40c681991a654db669481931c694d7e7458d6103163b32982c51f0cf54946189804f00a64942977c5290ac14a5e2f884b925d60cbc1c586bd0eb14a4e7558d3903263b925b4c321232529b643582949173104c4154411893e12745b4409b81360c543ae875f0be212e430388b9226a104494b8635081a102c24383cb0492092c3b990db05aa29b4949928906fe01d443782d501ee2c0e5818534a52f22e42f8875f0eba026c94b526b862a3b1e7ea926b060537966e58ec71bca3c1c69d8eaf006240aa94bc2d5097210341e584870816104418a8a6d252e04ec0619292a52f4a2403a813301f54a4e18a84b902764d7c05e82f704aa095c3ac802b0a9645cc364528f9f720b62768c1f703e63b4292dc1fb1e0d3c4e27484dd0cf529b60a2814b1e2522e645c8a6d249717049714f25890e101a536c0f114d93c561858f1496073af46a381931e7d29b645c8fa11172030c06f80db01da1d7c2f884b9062a472c45c875d01360b5458182f925220514944813b090e101c86d81eb0c5e164c94782f725fe0db418f91410c0e3c9453685350466464c4d74b03862a1c547ea875925122c0c17e825525de00aa792c09b019e1d7c16a8f25133e272494b896c9e4b026c3ae8869097217c48e588b9062a1d7c16a82d90fba1f8c7d887ff097e12bc792924b0eb20be49488145251204ec24384072616436c982524b862a1d743af87150e921aec35a8fd51fda4a240f582fd16053e06191925a9e2713dc27292929d8f3be469d839d1de12acea02896d133e08b44c348b995660cc418f809b062a1d743af85f109721c5407480f101be036c07691cb11720b741e184a907ea0fc424b813b1ea60444944930b09ee10c246ac309067122e68e583151d8e4a2427b84e509e622ac45c88d5119e22cc44b867b0ba64db432c85a51e253b1e09d8487080e1dcc86d924b260a4db44cf89dd13be104c76381f51f014db69b6898d132a265ca01d20528030c2c7e6536d845e26bc4d185a523254c1677c8d8d1a76500c85b83671de20e741ed89eea4974c2c093940305aa4806a028a6d94da267a7a0cf051b1a3be469d8ef107be0e744f74f339b1a06f47224ab381e22aca792ca0d143a481450f42a186420a826cac323061206949b1924b08e514d675e8f411b2a3ccc79f8f250a6a034a559c5f109720c5438a8fd501c203a406f80db23964a242f884b90eb2026c9008687062a1d743af813b090e101c86d9305264a29b45595325a80a3b8a982c75f05a9496e190899ca4971f6c23d847d0aed2c26191901526c6265a536cee31d7a07d47a04869893e127426fc49b1745026e2f884b9065e0c5438a82530606026c58484df081a0f2412582490365137e04d8b09097217c4208875f0eba0cbc3ac8a6d0d7a1adc18a87151faa094c18184df02224db443481b3247a3fb40ac925a90d3026c536832f097217c43af875d09be04443ac86b725d610c41e4886889bf2c2425c85f108220cbc3ac86bd0d6e0c5438a8fd504a60c0c58182b30446137c9548fed247a056406181e896130f2c58444df8366137c982409b862a1c54197825306061d7c3ae84b914da026c99280df2495026e18a8715065e094c181809b0be212e43ac86b71faa2c0ca0082b50be212e406180df2396501e09d802b090a042a992c0e10be212e419787590d6e4bac3af875d062a1c54129830314da50040888431013606cc9928869826e21a2a00c253062a4c1426f80e124894c160b1930494db0c540898a6d1612121c05e813a961317c425c840c94db00642f884b9065e1d6435e86b7062a1c547ea80f114da3fb4583c157019207a2536c0f101da1d7c975875d062a17c425c832f0eb2094c0898b0308ce0ad4343940301c250145598987045a29c4539940114d92ace5838ab316115016a028969045e259aa02c23304722602581c2910c8a2c0aa01ce091a7604b46f2524b822204dc925528b8ffe130a581d35d25152ace581881315660c4458454018622204a9ffc4850c9d4cfe20a933e867f0c9419f8e6aa75b480c25c93ad0b6240e29fec33f1f354fee1928a28a75b02249d682ef0ea94fe628c85cea7ef361488f93f58d0a0fca9dfc687084a11829c2d38513a54aee25592ba8cfb148433e53bda77e4ef45a553bf8cb64efa9f9c5210d054be65bb92f916f5373e2338f089b6312dc3ab46499f86192424b4d1f9b62373c0cc8d1ea7e3052c013801f024a0b229f7c5c527db19cc39753eb85de1cc29f4c14f1a594f9e19f8852a7cb0c2c7d293e39f7221ea445c88b0dad498e18c9262a7c3064c75c53df85ae3bba9eec13b220a07929ced39d15dd09ae183826aa7b7041c80952cf80a207920fccfaf0e224b3c0fc53d9860e0cea9ebc30b0e494f562158496a7a71a94215845697572d3c5d58b2aa0bb152c82e53d1821e45b29e7c1a5061a1dba393c30f0e4d) (ReplayFast.packedGroup 6 0x29cc51d4a75a44e10bc0154a6b91be28ec195889c8717026c3b3821d0c5229ac1c580df01b6100c1de83bb062a1bc41a48d8528aa510a539c32506562922535c21d0c5a17d4314862501360e2c06b8da910d24a4ca344a3b89623a1c25f453588a2518a1c5c21d0c5a03ec2fa8629062a03149c8824f04a63a64949941686cb12d48a4421d843a092431a86330456026c30380f101ee102c16390ff1d2e0e2c3b0831728b2436c33c915706ca04ec145936d0a6922e6a2784be8717102c74b82c721fe1d9c18a813b10d2044c088838b06f64c7c1bf812522ee51b43b386e5097e0b14410882d1f5e1e0416c947287170b1c18a813b0222044c3b3838b06ca102c74b8b028717102c378846526c23f62149ca7514e628ec5348a6b096222e210ec21d07164c641d28292a63312ac18b834b0e524d8498c80df01b603a4944813aa633518407d42938716087425583170ec21c4c149863928b215042898671263203a41fe813b020e486c21892bd0af94c661c5821d0956516431c85130696150498c8317272203ea46ac32511a90e2e10e834b01361d9c9b2862f07160c5406284a901f63ffc09d80df01b604449448863028e133e9b68894871708741a5809b0ece4d94317859305264c941c5837b077e51b4924886910d6133c9b6946ea493146c18a82c724914c9618a80df010203ec111939104a650821c5c09b0ece08741a59365282a41841c584b5263a4c9407480b3017a37f433b8d32a64b0a4c10e862f01f6038474b9293264a25b29b2c6390ade1bbc2b49319062a24427a0c4e309e2174a10ec40b01b6037c792829301d20c5409d8113043a3d0431787291c6a0ef4699943b11613d061d287610816037c06d8f25062a03a409d94790c725164289921b077215f210ec40b1e4a0c54074813b0226044406d80df0526026c3b392671e8251dc7a98677043a174ca0a93649e83102c792831501d204ec08980e1052643fc7a0547989d613b49444f4181361d9c93383671e8150d61a5814728694e4e6a9839b1ac1496e1478df105193b46768925b1d5d4dde188872285274ddc317939301b6037c070829306963a5c94990db0ec21bc418a8d3326aa0b741279417a892505a149d3772726036c06f809b05261d8437894779e4a036c06f80e9062a04ec9b092890692138c278821d0ba50a4ea25862f0ece0c5c2de872926c211b42338293096a50c29bbd39301c2026c31c86fb0ece436c792846d08ce51642b58571096a19c48e58fa709f203a49bb4941893a126c4a05377828a2acc9bb8896a727102c9c986fb21b54e4e07d863928ee1bc49c95477a1b6102aa34d475097e20b43c08ab328d151d6258897ea3cb0c5c0a38e990306094c01091e4a2ef45dc1df547393c651c64e4885313d951be25f896d104625f48c3c30b230d50868ac83ed24670efca054f4195663d028abc34b06fa48cc1df931924360a321d2c3c30b7a508425390ff018218e428a80e9074a455a6f2cab31bc90a4e18b86390e524d84148829304ae21ac9c783bb0696461275dcebb031e3502a36c4b1095e2882a35c48f081151a64b4897d202a25b2a33ce3308153f661a5922507123f62a32c48f092a1032a09d4330986208c4b6941312f94cf625a84589e5f0c4ca1f933d1e5d45de4359176a8c701fc1c554618e524e4aa2fc54f09f14c660a59318a2ef0db490d84e10e0e0a3c12986cc86d3013c1b44da9862a0f0c254917707de43fc8748da8a8bb48941c5531985fa095c98c5453893a126c5434de59a763abc722818b1bc93cbe189943f1ad20a440ac94529a8735041c88d429e4f3c9c1c98f2ea86750cc771543d8cee50f2928d25106cd50f60ac8524a63713e40d6931a9b8f07d46e351d58e4a3ec419291d4a6630c4c1419330a49349241b68053027550eea1d8d53287a3582a2dc4dd0715516618b87349bbb37744465207a40e1302743ce871041515e1e58408a8ab0c5400b939502ba514e12b9226a8a3130ca27c3eb05b150fe0a2943ea83f507c3b3542589561cd2a0fd41f09560d3ca12427d9a5e09f464c8be1032631d2a26c325205d5106a208c8ea897123c24a8406a893127c24e8a90a52305140a49290a2270e84889544786fa1542a22c39f1ec5510e956828ea8832f8c0cd8caca66f1bc414840578226032402b5321896a4cda949d321252550eea1d8f6907263ddaa1fc14903cd50f61c88d58a8770e641cf8f5e96c7127424d8b62a87342f44d74959893e126c4ac534786164d1aa1bc51d0ba5501e18a9289255a501aa1ac54f23290d9626c836510de147c14954339a8e066c79f5431826e3f0c944542fa81a18e2872c51921ca174aa16c5130a2e0a3a5b7c49f09362dba7a2c309132d3af67088f45053a3af2928c05524a150ae24e849b128950a600b8019284f0c5ca12d1830e693c962418f24a41312c490452c9822603240ab805725921bcc92854239c8a3abc0c58d3aa6434c84a1181911a61508e9908d48a843129c1f74e358b6e16f41b64d33862a4ab4148828f028a4a22694ce351a6606246944e35832a063c71a541f8ece1b2c2558496830f061c22b541d85ee0a52a0dc98f143e16945005419818200aaa0bcab312ce25b46ca896896d34d7c4b6896b16d225f2a0ac4e509e6174a8d2c51d04fd418626e91a49e0f01241b44e9d80f2)) (q (ReplayFast.packedGroup 6 0x1c5c38993ac9837186c5f6444f8a96113c36141e38e321c4c0438c1b03c64dcaa0fd2330a460d240a2923709fe33d2a0bc501073e44f2a0accd90da2336a91bd4150742158430d9236a82b1c6424a848f091232546678ce920ba151c6758ce70da218442af50c3873e32ea41acc95106a430c6738ccf080630aa33ec7170e260a1437c867ca7e71c5c389828527e5504ea09923300be324ca0b9415193d505e27f91f51942151464e84011929505629187170e261a0e1428682a82748cc02f883b209a504c64e85472316324aa09cdbb1846210c865805f011a00bc0748c06a2d315848b4885ca8171e0c865904d108614ec2b284410d9e1b1a9f7c6ff0c7d4eb6142867ca74f151c6695365873a338a9b0c60d22bd4cd6919854719fe06d402f8c9922be184c67152c18c4e4b02998c7170e2a1b0c362844105322192997c68f1a352196432853aa64b1c6438b834b274d43be1cc806121dd4c6638c8495091e12246658cb9262b0d2c82e52fb805e00c460052df995e4b043198cb49cff1c6438a860503e239fa964c3e320a14b0638c871303ae4dca959c44f0d994a468748be6a50f13f4304855ea4c31c4c38a8762a4ab33041cd8ce0a49349241ca839b197149266678391197548de3078c930a8e3272919c7190e2e05141a4852309f1481e63b8ca50a5e481c81e52198a5a14bc63d52078c3632a2732c50109fe3322211c3d90a0e399421151f380ca06440f990d09b0706e46c151e78a020e4485651e58a5e158a8edc38f07b2141c844800120a1472e29e86290af5434629790d0a367484c1f592daa2ef0c9424f896ea2af177481745ff8e2a17fa1afc50f06bd4526038912ca26f03141f95101853220bc6f050978066476a843c1d51b09217602f818f011914ee29d908690970f8c01d884b10b942360208154a0f34acc7d95077896237747d950578dc61ba43758f46a093053c71e4fd99a9639740c58ec09e83352c77381951cb93a86258920686bf415c1af4de580e6060a6cac59d1f452da6183823d0b3e412253ac251212d29ce11e936294d712c41858325128213024b7c30b2426250691b882c91ff0c2c11e859f1d424d8a479c67528b1239630e877f104d23863ad93ac8bcf0ce494587e289930cc43a944058b6241da1d2c30706710a4e25784be84eb3e94331907884e301e480f4255a8ba102a10ec32b2411015e04d821d00ae18cc31a82490c5a02643b382cb0dfe03dc04c827525be08ac18a80f1058e102ca32833302763f54141811302223f64a36935f097e513c4b64099862a12aca2c80f7265d015e10e809b01321d8437986fd0dfe015c13885f50186031405980bd05963a6418a8133074a0a540a5824f04aa0a4c933837f24aa00aa149c5f51d32175c9af944914e60a4c4b38a57045e36521d2cd85246509c602b86250bea175c10e80990dfe1b9c16586fd0de61d8418a809b01f6037c06d8403077a09d41d292c9252207a40ac827114d629d21d2ce99281509d624c90ff10d1015e10e80990dfe0b2c37e86f30ec218e402b80c3017a02cc0629123282a09d406f88e084eb030c0629249081644fc1df91592815015e10e80990dfa18e437f82cb0de61d8418a809b01f6037c06d80e1066609d42e09291074a079417e829500ae49549444057a81a015c26488f311610e9698a8489266109d616591410c72164ca0583bf1b0a2da204cc315043a026c3b384ab013218bc31487350a260a1c14283a50276030c05e80e906da102c86d840b0a820d2c39a85130afa0dfc13a82231bc909d60a392c1203d026604d876709561b2c18a821d11ca175c2fa85ed0bce1894a148735050e19e414282750276030c062809906da0c0c202831f06660aac4b7894126be28ec47f496f862a12ac31287350cf2179c2f69429043a0a1c09d80c506da0efc3388285244e23cc9af88ec91cb026c3b3821d0c7216fc394896f11c93cbe16592fa9d0f0b2c9434e358de6479a2b3c1910acd36a618d93ee9b1b00f48f94d298a2646ca217c25d085d03f60c980fc8fe301b43f84b038956486204bd379012d221e25988868f230e3c3c84afb80ee427a43cc06d10f125be31c831505aa094c93048f3869650ea472c09b0ece18e42d584ab0d960c5410e80fb027603849228283022644dc71a8333055610145598d8c91c33d04264c31525124ab414a4405a1b644021ffc32915f50e2e6949422843b026c10e831304960e2c2eb86250c5217d42f685e7287e030c97180fb03d6037c06d83ff080a035c180941f28624a4c3b08f2f289229aa1c5c21d0496030c1c5862f099212ac99a945889930e2c10e824b018603ec06f80e10c5e407c18981eb05fa07a40ab92e301b6026c3b388690df61b8c37780691a660a447fd834f0696472c99e84ad097e208445388df262623021c5c21d049618e4264821d0b7e030c4348593049603ec06f80e10136238494981832282094c1c548e1a8ea51ba1c5c21d0b76030c97f836d0496026c2df876710d203ec06d80df09d64e3c69986510de250cc4b8896f0826504a10ec09b043a175c31286290bea17b42f3862d07161c4c3b0831709565164a1488e107fe1014a0f81471faa4a4c18f88ff11e6238e24d8a3a91c303ec05980c5026619e4338908d062e4e448f292ad2526239447188e128ea514c11788b894e7) (q (ReplayFast.packedGroup 6 0x1dc42a291e70d1233aa1b9c52d11ce078c050836f054e1c5c3898c950c2e29fc82f83b7086a0dca473c1e30a0e164c050803f054e1c5c389860711ce14b42b0850b20be20f46c084351fca18fc6b88ce119d21bc433d48e78c0e078c28380a1007e51741b782a70e2e051467183d914ee23c482883bb0fd6011c4248163036a44c49138cfe8a17141c2968561107a3f946b88e8f181d078e050945d054e1c6438b871303c6339428e85cb0c0e296c671852d20be10d4670837399d219ec3788cec83c75174153814503c6142c29094630d9e0dcc38c87170e2633c467785cb0ad215d447684f886e71254247848909260dcc443ccf12246482a285c0a103c60dbc153850b0aa60edc53c843519e9142e05081e328ba0dbc1538a5d11ce10d453c88f507720edc6898c4083c70284a2e82a7227a078c52e88e70a1610d453c88f51a2633f462088869a271c6438b8713028a448c28e8c1309f215ac2e54a5d821a0bd424480a30275078ea2e913d014214b40f183db01a62a1c30d860f086a327c68992c11a11078e050913d233a1b3c2968553021a0dbc15382f50e260bfc4738207086a1b443f38a791532417c82683bb0cb6181c30d8a5d03c623dc1489423180a03d463a519d854e0dcc8f3943b11cd44f638b87130a4219ec36786f10dea34141b98d1122463072866d0812895300629686152079239e68491231831221e1538c0122462fd40308035233a44f233ec56b0ec5028633e910528ba0dbc1538713014233a44438bed00c200d44738c0f2592338c1dd8a791506196486691e6a593441467482a70e321c5c38981450a2e4b2467283e31bc63eaa964c5170e321c4c52d85ca9bc72a444788a8709f219642b68a8e91cf4414674850b28ba0dbc153871906021c5c17d8713028a448c6728de3192a239c28b8fab07724b2447e84f90a8614f463e822119ce07d452a52c98e321c5c67686fb24c215ac27c88f50cb223ea7d5c71314f22a0c32c8ce115021bec67648e786de0d0c3898ce3077614b430b8a7911ce2a0c53b85610caa16647d54de3a8ba0dbc15387131b02075428b83bb150629dc2d28a3c910f028433e92c9192a221c07a8c0e910f0284a2e867d1bc633948828ce90a160a9c38983e31d1e29dc5488a871fca1964443883d076a479c67152c980a208ac65482830f1e030ca2a4e8f80764b226f1c0510e321c4c891851d0f0e172c6078c951bc6339c3128cec9bc70a9c6f180ed1855296e3178cec814319f452d80a09a1f172c311944a9883145c15387190e2e051460a8d811936310427c85430a7a320c623c4d71a0d310647683b519e1300628b82a70e321c4c5ec8c15006a172c3118e8f182d296e1ed83d914b630248918cae94b7429c141851d0f1e030c60a40a18cfa0144a2e836f054e29dc54380a11a1e0a0c1dd878f018603e4a2a40a18cfa5174478871315220a9c53b910500a20dbc38c8717028a300432c8663151e296c05083bb0a2e4a42050c8f1060212540478d33016603b40504c018cfa44146594a6386de512a443d45d0e262a442518715152623c41538a7706de1c6438b848f05f60bfc2498145076e145c68784f90a8615b429f82c1151e115c531865915120ca4443467da8ba30fc6008c39150e31043898a910cfa311c32c8a8f0dfe3122600c3d907b631148918c00a8c71484a315477a09a1c6438b88ed09f2153447b8c78a8eb1bfc3655473831e3262994d3291985508e38b87150a9a0acc36254178fe63f94a395329840e1f9c82693290a9a23dc64053298e2e1c5436186c508820acc29d8c8090bf51d42b04665950629e43318a5886af140432186d10aba20f47f2885f282e0d741ab866528462fd2107c7190e2a083c994547597fa064c64554739a3233349d68c48a14f0144853546f9a0a1b4468c54698dfe32b2a31c7170e2619eaa30cc8b031e328aa2fc1f514954a462b684f8854f0e34153945f09b24a44a308397072632eaa30cbed071e2f9a948c2a7071a517c26c929117d632e41ce8ccea8bf0e34874945d892a12241f8912307dd41968328bed0732333a153c2a700de123c948849508114d966698cc3071e338a948c38d26ca4304948545586020bd40af81650a3a07aaa21d0c9225a042a9b2d365287e0e34a2190e919854cd6a1f81450a4650a46408d851932063c99a5087892a12243bc908707e9510e9b2838d0742510a227c6cf0e2e1c546609373089e332a9b9c6cf0da232949b98cc8a8a743a466354498b0a18242d45443a1d232ea948d365071a4a429b2d36507360e7c1c690c117d94d96a1f936517e60e34860543f828a145c99252b38e2e1c542a592b2a32f45648cb8e32a8773f6c10354338c2a158441e8fe5286230ec0968c4ea50332b46528cb3187218549405431806a35c2a14c7190e2e0d2ca2f54238b32001486f54218c36183c64e51a38e2e1c542a686c298970e7c63f867d190e440c64491f5107a210c7f290cb1895440e38b87150dda113a625c035040e30dc0288283022a040c8d18c4a9cef48cc2a38c850c22123c1a481450a46122438c849520ba32241d08c7f0cfa0e8c64384d923ea0f343cace77107d100663e867d190e13fc1cc8061246601542008795190a20ec4218545209a432c644806b011a312c0189103186d4ce638b871526714eb61c88206a6e7) (ReplayFast.packedGroup 6 0x123c30a8c8303262fd43c9c0ef08111e46a2e83751122298c0f1836f054e09cc06b88fd033e1f9c3f5904d100a23dc20e861519050dd6531945d06ea1e448918599182623d447e8bfe8f230dd43038a6303c6028415388ed0c5a297467e8c991826035461780d71902063c0738bf281ab141c033841d0f22200c4008003108e3f94826879323b60354268822d0b51297653188ed0c5a0dd452dc36f092a123c20488fd8142035c47e8a5b18ea066c0738bde94b702840c9819101ce2f8247ecc0703223012476c37514c602841b78495091e18fc34b88ed11ea23f40758c05032603bc5ec48fd98422ffc0c980f517b523d61b78495091e4772476c36f092a123c609885f81d610221bac60714c6078c050836f054e125424788ed11fa0dd431f869710be33f4640850711e3452c747485f891e12541b78a630d2e078c478819f1fca20f40f185010a5a0a9c61980ef10bd0dd630388f1054e1c5c3168c9b1932308c2838e8f11ea035c3f386cf18ea41340c9853b17c2323c220903506ea41a247ec8ed03c6181c4788a6328ba0a9c115863f11f2370447dc6cf01460c0417a822b03d61c5c38a8cfd185e141c74781bb01ae1f9c5708c81209a14ec220868f06ea340a47cc0a306020bd411581eb06de23d467e81bb15ba2b3ca3483b691db078c3038a63054e18944768d0511eb14b428091d691db51742cc851d14c602844768c8b11ea064ca3948f599160284651819117e61b3c05082a7032232b481a90a71a0251bc62193291a0523c60338df691df30bc6118191184123b61b788e7892a123c34b48918e321c4c9e2478784c24a520f1d45d06de1c6438981e31986145c3c38d0f19891e1e0f18cc319760dbc38c8495091e1c543c386070c1618646638c91042714f4302821308111e1e531854d0b26078c66185171976517438c83010e2e0bd40a2853d09f200640b18787181607ac1ef862b12911e1e0f18cc30a2e035c63c80a11b0232440c780e717cd15361b78273892a51aa0f1ccbb01425174153852d03c6309c33287f7108609cc6488599198a1ec43679373199632942a6942317ce064c63c467d87be10722ccc7190e2614740eb85d28a9b0a9c8fc8cc50f621b3c3658ccc84e70a9c0cd81910c3632945f38c79206a01cc3708e6519964dcc2ae41e38a5a32ec05082a703c632440cd81910c3632945f38c7900de40d43708e6519964dcc2ae883b209a0dc4035844104e6313a0f1c0a106de03bc5f3819318f2035ca2540a1854e028465d854d187644140f18cc30a5a39942cc8c0b2246331430a85611076413433280e9184d1996033918a8b3302840f18cc30a9a30ec0288cbb28ba0dbc2cc8c910f0e33141ef8615151a3334316944a8b33028c050854d187601441159455050632920f1c0a128ba1c64389851703c6331433e85ca8a9b0284a2e87190e261534662851d0b96298c3128ccc8a9b028465d945d054e1c6438b87130e2a05142c981e3198614b427e86150ac220ec2a688ed150629dc53f85a507be28f460581d50c721994a3b90811996166463c4665854e1c4c29081590cca33222a6c0a103c6330c27e852d054e32ec30a8561107620bc086836f0e2e1c541db83bb0a9a137429088911996239c63c93311bc2118c74248e7821a43dc94048918142078c66184fd0a5a0a9c65d86150ac220eca2e836f092a123c38987150b32298c63c869781ae10222a6c1e306de0eec02383b70142330c27e852d054e32ec30a8561107641342c9945d0e321c5c17a87130e2a0bfc0b2854d19964dcc0358c4f14c6166463c91072102152447c88fb10ae4cdc31f4599a09a20bc1a1813f1bc214ec34b86990ee22ac42cc8a928a9b02840f18cc309fa32ec38c8717028a224427c854d0a8a31e48f88cc691230dbc0f183b70142330c27e852d054e32ec30a85611076164ca2e83430e2e1c4c47e889111e223e42cc877107be302c6c0863f0dca23ec329867b1991078e050945d054e1c6438b8713028a145c473867d03c6332c29f84f911fa23c42ce88f891cf0dbc38c871711da13e4344c53d2895078e28b80a119760a9c38c8717028a19f40f183730c1618646638c910a7a083c73f8c7883c7051415380a10a2e19f465d945d0e2a1b3c0f183df18163604648861915564c8c348868f10ca31e233ec36f199a142e314944a86e70dcc47c929115510dce2ba856b11f613e20f1c6cf0e321c5c389871511e213e433e8ccc814351741a182a70e321c5c3898715028a028401f81e30a0e0dcc28b850b07b229dc54888f111de2a4c82884f90fce149c2b6853d0a7e15ac5478a8d0c16165468a86890ee1142e1b9851703c60284a2e82a7028a142c38b87130cf61bdc654450b8e321c5c3898ce91f5610d46f18a9911ea167427c856b152d0dce0f180a1007e5174153871306e61484285852d11ce33a421a8a99150e167482f48e79ae23f6c600450b99c634041ec8435150d0dce0f18507014200fca2e8343054e1c6438b87130e2a0514473837319c60f6454888f111de2a4c8288a8d0b2a13e43f3860b0a4e20bc67f8771210215146408d030d2a37821b9c8e703c651741b983d90c2a2a321b9c52d03c6141c050803f28ba0d0c15387190e2e1c4c38a814506e636042858c0f0c120f8c7478ce7152223c44778a930fce3f942ca84f9107a)))) (q (q (ReplayFast.packedGroup 6 0xeac896910b186d131603a84c503220d5c64b44c58a5e0f6430a84fd0f2a15821f0cc85193a18e40c88a8c86eb01d41abc3ab0125083e03d859306960014a2e82a70e321c5c0a28bf317ee2f9c30a854707b213e42908bf9012e083c3ca87b0841f2fcc297852b17be2fec0408e7d0dc2510453b8a8d151e0efc372863e812f1b445fd8bf122062f8a03dc005054e083c5f98be700f62f8404b8bd9033e1fac402860b0cf9025e2eb80eb28c901ee002820f17ce0f641a08bf30a5213f430585d70b260d2ca2e82a706020bec38982ff092608ac0a1884b0c722c3c5ec8a8d175e1314110804d288201ec8bf86e1012e4fcc0858bfb17f20a0c1ab86631669083e002860b0bae164ca2e82a7041e13f41ba822b0c720f841ec884b170a0eac26280e718211316546822b0bae0c0417d82251d2e2c3c0fb88ee87c308ac27e860b0bae0c0417d83e101ce08946138e9723e631e21f0c22b0b260c0417a81eb18160f7c0dd8ada86eb0a9c002945d01f2182c2eb8593192218e41ec8b850756325a107c593000a182c66183d9041e326403a804706960c0417f8493028a33bc1d59443005603d4835420f8bae5174153822b0c722e14103c3ab19dd05be37e857882db149c29e853f0a86335c66d8c7b0b0a190c09f877082c7064c02f90d082c30a0c3c7414383e207d474b8bde828341ec42e40d5831e017c77f885c80c7081c6228283195d001600482a70e320c0424a8717091e0bec24487130e2a0514a2e8ccf19760d2ca1f8ce301aa0014672851d0b9616647f6942920ba3254293854718fa08846758ce7032207d48bd8a57149620ec1c0882f149e1a640b7400599520024667943f19c6058467480a101aa06d465d850117a60a9c386816318fa4564040917f05320acc6298ceb0c8614ac0028ce71cfa035c64a8c2b0c2e018c2ae883b10861904865869f088240ec67083ab17da00d40cd808c800b14ac32185010682161430487770d3a20f441d873b0e72211c7f290df0c8251242d38141000a050c34f83d307c21c740b6835c82c70024667943f19c6058467480a10b2603540da8cbb0a020d04153813f0a5e058c26e820f19ce16143048777107a211c7f290df0b4e3a3c3218655181e33ac67681d50dce18e45e0420fa87e338c28082a7041e20f47f28e8f181e075464a861723e603a4615420f8a5e1c6438a855d0c0e185c30282451929058ea1f8ce30a5e04fc280834106960a9c38c84950e2e123c244814520ba429c27c8ceb187e151c3218207098a339a0b0c7170e2614843418ca881ab0024667943f19c6517415380d5181e078c672816302c233a20b1c1631951078e38c8713286d058e0508cbb0e260f8c0b18bb319c21bfc6764163997614047478fe5107a1ddc67383e319da058c37f8ce082c72b740dd859f192a18b45d640d58012333ca1f8ce3197651741539123009a1a14672816304c2148467480a119520a0c61f8435040e19a406a87ed0c8621846758ced09961b9c2ce859f15b9035628082070cd23f942698dbc81431b446758ca922063382004c2a706de517405081e301aa083c671852d0a020dd467484cd19ca00242a68c0f0d0a32a41418c3f275a3f9441e8653192a066c0c8861717da31f42ae90f720cd194e1b78495091e217a2a6d45d0142078c06a820f19c60dbc1ba8ce9099a0024672852d06860a9c2a6878f050632a22a6c5011d1e3f9441e900907c633a43898c3f086a2b5449f8ba30b36206c2cf86530ab9133615391230a3a166464a819b03222fb46548c7d008e43dc853945519d61e1c61f4009836a078c06a820f19c614041538ce50a9a339c2c286090012303c1f18fe11d1d002606a8ce5041e338c2a68ce70b0a0dbca2e80a103c60dd467485010a5a0d0c15381d5192a066c0c88bed195231f487b8ceb0c861b443bb883d10763f9486f904d040e00241bb806b099a30fc2208c5315f630aa2a6c0d519ca0dbca2e80a103c6083c671837519d2140429682a70a9a303c0ea8c950336064430b8bed195231f487b854919d6215c3688c530aba43b4035454d81aa33940da81e3041e338c28080a106de0a9c180849505ea123c051803b07c63a3c0f587eb0d2e3fac63e819317da03bc0568c2a86eb14041538495091e14842a68c950b3236046728c0f07c63a3c3f5884902c206d4a248ce70d2e31f40c9837482c30584654454d83360dd65f690351951083e1b7944b01aa0dbc107862919d9083e38c853d092a123c38a854c81ab078c050945d06de0a9c38c84950e2e123c38a814514c6083c28b853d09f20064718837501aa153630280e10811035618082f50c0e18ac31481eb0a9a0f6465180d51866035ca3080e717f915363158c9b0a9a035c641818f01ce2fd21bac7190e26188c2e5420f83c6083c1ec83db06ea33f48918c1286eb0dd453181e3041e0f6c52d437594c6078c10783d907b60dd4a2e82a70b3218b467e8c1503aa360407586850a4230c46578283282e19921bad45d06de1254247889119fa305442f8a5a841f298c0f1945d06de0a9c1ba88910f2233f410782731932033c30c8b850776039c6828c1311f623e2107c89119fa141c153820f1902153407588f118251e461ba945d06de0a9c3c888ed170a0eec077854c91eb1bfc3b248ed94c60dd43c8820f28ba2244050836f092a) (ReplayFast.packedGroup 6 0x18ca14852109f63a5c0f89159001250fc03d8085000a517415387130e2a18540a083d928623f9441e8161193e058ca2082b3194214ac368855c82c729dc8fa83bf1942440c6474161a8621fac3e283d9006a18540cd824315262a448bb842282833294002807b1922066c0048615028a02b4031942909f63a5c0f89159054e45fc1598ccb26e614ac7319433036a0582031c009015a50fc03d8005054e018c0a0861509fa058c6488c7923e6017c613836b0806331a0b1c00500120a9c03d80ad287e018c0a0861528623f9441e91d918ea066c62592068283330c64c8c81006a141c1ec814120a1018e00480ad287e01ec00282a700c6330c01a850707b241443f588050e261c5420e86070ed23412031c00900f6001415387190e2a185427e806318f214bc0c9805f23b2058c41d81f1105e43cc0b683df1816360407584dd184e36ec66386050c5a33320b6c299015a50fc03d808528ba0a9c38a8a7715260efc959844f19962a3c34c84631511018e00280090c2a02b403d82a728623f9441e91d918ee4fcc643816d0f621b44031416d8a56018e644910318fd0026056943f069601ec00282a70e321c5c0a282070012331467e803507b6140460a804d03c6341c2a384f90a4234240b68c830326017c1078c9b03aa057c04687851fca018a107c1930a5e186c8b4416d8012051438b8719015a0d2c0f18d070a8e13e42908d0900f6331401a943f19fa0a9c0408e7d01ae05b4618805b011a432c42191f519e2021c80e8cae83c70024056830105f6175c0f18c831d2e466c00480ad03c6320c74b85d70995078e0048005040e33141ed8c15015a50fc67e850100f600d4153819300be40ac1b58c3101d6326a004c207015a50fc1a5807b000a51741538717028a448c28e85991122078c7f694290a8e00241ed8c13182e301c602850123d500260a280ad0a3a50a4a2e8599287e01ec00482a719860f8498c8c9118f24dcc02f8876840f02b4a2e830105f605141038cc507c214742cc85d7285232440b6822118f207d45264207815a50fc1a5807b28ba0a9c38b8145006a081c67e851d0b3222440f18fed285232642938547190233fc106c1f501a9081e03d8035010a02b4a1f8005040e0efca2e82a70e2a140482387e71fca20bc41e820d1526083c44884d30c0e4bba107c501041a02b403d82a7041e320c297805f23ca43cc14c86912566021a107c501041a02b415381452852148468491f5010e440c657420d815a01ec002945d054e05b40c98599195e320c9f99103010239f468480871a0e14ac368860f0ab9081e056943f00f65174153849514ee05b42cc8cfd0326320c74b854f010239f4106825482db05b4056943f00f6051464c8c9b03261474a148c7482db02b4a1f834b00f6517438b81450336063c67e8c811122078c2a78fec815b01ec042800528ba00241538cb9015a334c1dd816d19aa448c2cc8c0d19260f6c0cd8a7682db002465c80ad19a61404002807b010a0eec1a0945d054e1254247871307b250c45c4893914ee1f9c7f28193107a329c63d93f30d2e336466b85850a524da43bb40ad80f6002465c8035010a0014a2e82a70e321c5c0a28517040e335428383d920a21fac42480ad036a05b466b853d041e13e4303893d20b2337437d83b882db182c89840ad801232e4002820719aa0f6403d8035054e141c82887e70a2e0d0438c8717028a114c718801909f205b466c8285194d01ee002945d0012051403d8517287e32e4056820719aa0f64a25820f8e321c5c29e84f9129218a466e4207801250fca2e88910c5e3372056c00900f650fc0568c93000a5174303861911223352056c07b001250fc5f582b7036a32e428b800528ba0a9c38c8495091e1c540a285991b023354606850707b23a3c3f58849015a181c305821319ad02b638c87172262335c29e862b129213e203dc00900f62fac07c8005001232e466980ad19aa0a9c6498207181a083c63d856701ce30a2107c8e72895081e30a8501109636ac1038cd701ae30a2056c00919721404002945d054e448c2cc889103c630346498607036a00ec1ed819f0fd63f947f5883d015a30a410380d719ae14a42ae8ca727e643dca0a420798f64864262407b800a51740a2807b040e083c5fa8be7224614742cc889109a62f64a148be10c0e14a42628bde841f0d5c1f0820f19e2134e1a5800528ba1c6438b8145224614742cc8891285213e430385270a8e305c64e8c85098b064406943e186961c6438b8145198a331c28e854709f10d5e002945d00120a9c0a2860f06ae331428e859903c650a498c8c91036a31e49b9819103ea398a1abc529000a183c1538501041e0d5c2ae883d1fca067c24a848f0912124c44343578d9e518c1a58719092a123c244814519e233d428e86d120ba33da107c075008e0d5a103c07b06960014a2e82a70e320c0438b82fb028a33f46618bf3224614742cc8c13285213e464c83db1902151c67f822103ea081c585407b854e01ec10783e1198603b461780f901e632646d58c1287c301d402383e106ae33021f0c075008e0f8474b8375098a133673e84cb841a5192262c3e119e60a9c24a848f0912124c06b8c97185a36ac079920a87c300141ec8615008e164c1a5945d054e1c6438b814501f20f842a384f90a42131463f8c8700ea)) (q (ReplayFast.packedGroup 6 0x13d425c85a7018619ec2e58d9f1f1e3e341f18373129d1dc647284c289d7221c27584f10c0a0d2c1a6834901c221f43b848a1800a079a443c5d7119250ac46f88871475224618b909c910f0c94457484b8962237a3a5c8c900421d2c2d3876c869f0d341a484a9019a0fc2155c4a70b990a9e185912082730c2c23940218052008409c82a702460d3c25c82aa889f0c1c96d42ab84fa1c5446688a7114222bc4608307095e4b6c3f187ff242e212c45b42a789aa1d6c09c827d241e227446c88a1115e22f49f288cd113a08dc4574139862a04e4153871509d6138c014802100320cbc35682cb0cfa405c129812505561bc46dc828e854f00a40108123069e12e415386fb08ca0d2c1a6834923820eea153c4b906960d341a483b9054e22c209cc887059600840148123069e113c0108029024609f438a84f109c60d2470e936b09723f0c42581390b9635d471483e3116d221e014802111220cbc0918887069f0d2c1a784b70d561182448c227004200a4092867d110f113c0148021024a3862227c44f114d0f4e1e9886c90f30e646a848778ffa209a430c4b91095217e04d929c90bb1d74974484b89523f0a13ec34b069a12e413e4847824a0b123f6d16f0c661cd23f5c5bf21ad1ec62de90d68f4b0c6c2df872e8f2b053c11c8e3c8f23154c36c4787811604c23c2c1310f3a1f7c19c46698cd23c9c6a44779822a04ea3bbc34d069212a43b8c0c507e11c7625c85a68d3b21f409d46978952031409d45e3864a178a344c31d02751a160b58ec88d07129c8e3467d84a60cbc9a146699a860e641cf8f208ca717c431d46418cb23c522f1c307275e4ec22d4c30f1f963e922d3c71309563f0a2cccf71086a04dc6f7456786164b6a2aed213064a25022adc32b1475153619292088a1b33341c78cec89af208c7d88fa489a70cbc79744d189a225242d2891489a316742cf890a899b065c0c48ecc89970be40f243b987720e340108019012513160db8da288d7160c21c444f823a2302200c4b7092d0d7e020835e855712e415543e1851607a21dcc34b06920ee46a98d59071e35721dcc34b06920ee41cb839d1ebd0ee61a583491ec60e4c7b94373928a19644a6436b873e355a1aec0e908150d5e11b9014857b03b41dc42ab86960d3c8e742a7a3820ee2142c4bf095e230213ec5f1080d090e15590948427161c2c58224841b137427385ce840f186470084d10b51078e039912c80b7016c1d0808c83ab018401987a482db140c2b041638622167c24f872482c30f6c15e41438c7207a456941418a1a06dc2f18e6c80f7161c9d985ca80c7018c5518bcb0ab22e4a031c0631542155453e40638aae156c5c8400980820d72002c009195200142918d85214e498c43540098012018c076827280c700141d390c080130024002852302820584853814300c601eca1f93350ef233f203dc0052466149c1538cd519a630f43bc853d0a8600c46498cd7041a31ea031c143000a148c0b090a71b6a0a140a080092466149c6c281b506920a9c38c8717028a018c66a8cd9187a1de427f80311926066c30d820f246e31ec41f90810f8a335c1209199025a07c46148c5105624502031c00500f6051400285232852154c0a181611b6a018c0b18e7718e9058e00292330a8e50846da8143028a148ca14855300c6058414281410012149c6c281b506a20a9c02f81d5011a432c421941f0ac20e8c27f945322be327a0a1c0051b6a05841428141001236140da92330a460a9c0a28bf517d62fe43bc943f2852151c5f08bf317be50845fb80970322050c731416197c60504002923302c2153c653416182c205040048caf2246329c00292330a4e0a9c2a38163191e32c41068c7682c3002496f4141800a01ec1b78719000a0d2438b8523219a0014919816102822f8460d861317e614f45fb414182c20024153816d0c36184c1038d07190a0504891913303c5081e0029233054e14f467e8c81224644cc609416d82c2002400292330a4e36d41538c9b2246301c017816d1932018c837416d8c0e1c4c38a8c8f19461bf43b14161800a0a9c0b0816d193231d447b87f5100a107464b83cd042505b61538005246605840b680090a4e081c29e8cfd1902448c0c7816320dd081e03080052466149c15382071902321484487f5100a46ec1e68c7f04270ebc26c42078012001491985231b0a0a9c38c8717028a063c26b8d0719fe448c29f81e31a2a00bc43c837309b2170453f416d86de1a245f94161854e05840b68be117be2fdc0c884d682db154c1b78005246615440048db5054e1c54030806302da081c046802f03c6448c6238c9a840f1e0c880940a83c7301c26b8c1682db00246418c85224642ec60241618aa600146da816100c605b463a8c7f080231da0b6c0051b6a154c031806106de002415381d502da323c83f941282db0184153816d10b9075600285230062058c8918c45214e32ba0b6c2a721c5058e0028523005e4bec8538c0882c3001491985451b6a0a9c5f08bdf17f606445f1828517f211ac8fa4141993a063c64240ad80be063c9b0407ba10e21aa031c08506020beca20819b04f900260028d8510d612542448593018e0fd2002c0ad00c63a5c04084cd028a02b4031942909f60024a1f807b000a0a9c0a08cc3193200d41ec90510c322e320a0c145015a) (q (ReplayFast.packedGroup 6 0xf5e08085d728950f3e08083cf28950e66247849307310f3e00c8a7b007a34140808cdd196a001463987190e2e123c38984930a7a23a454190c509f2346427d8515199a040c3f9853b19160e66422846120ae508a081c0411fca401c004866302a500f667d810119ba0f5c0818bfd196a00f4376942319160f3c0028c730a06040466e93310a8a345c8d88873194603bc6194103996a00f4376942319160f3c0808cdd000a31cc28183992662151468b91f119d900f61e7810119ba00146398d1b007a2ff401980610732040c62c906d00d5040e0808cdd007a2ff41cc800518e600cc68d83cf0a5a140c2a98343027a1c4c38a8103191643bc85686cf28de10d414c84291bc2219468887ad225e1a3c345900709b62e6c2cd8832886b040466e8399000a31cc019852d0a061c5421a84f50d26110c8d7904f209513d6432868f16a9110e0da855328de1b3c1cc800518e600cc2968503068604f438986930d1a46bc3f987f7200e437c42181530b3605b41308d110c0e3fe221ac7130e2a2e6c3488b5288531c5c38983918a3219ea081c00518e6140c0808cdd196a1c5415883990a5a2a1453086990d2243c48d7403d9a360f3c65a839100e200f415890b7219101c60808495091e1e4a01ec10119ba322c65a83cf194610a401e8ccd0b4e33b201ec071000a31cc281855321b23464a3791f50fe220f40819007007a3122214c10107ae33721c8cd1b02023374247849318b211842228391191620dc1ebc39519d90e460808cdd00e629ec0498391009233321e7c00518e6065c0cc81ef994603e45fe4101800a31cc24a8101079e34140cb818d0332328c6458bfd220e38cc2a781ef24490f3e08084f518921ddc68d8cb5000a31cc24a82f5091e0bec38a82ff0a82431468c829504ce0f3c6668435168233ec85c87010afe2cf43488b2705920204857901e879f468467d4101996a33ec08083cf23c234121e7c101079e33b41d090bf17f90f3e0028c730a06040467d87771a3632d424a8489079e31641eb803d18923a4c28d886f02660fd21ebc7a3200e20bc41e90d523ea322c68c81470a3e50a201ec00518e600f438b871302a636341308d190df2428a1e7ccfb02021ddc68d8cb5000a31cc29a845109ba45f47498d19189247d48068d8c820322c45fe884b000a31cc6668cfb0202328c1e78d052172316402e91df0372344467d8cb50a22408a1e7c8b117fa33b40808ca3109600146398ccd0a1e010467d87771a3614ac107861b207a322c4218e3321961144046805d18b10406676884b199a33ec3bb8d1b17ae1c6438687130e2a22bc60e8a83150a22dc53b83d707b20f3c68881dd20c2174c2e887e9147a14d428c86271a0a42f462c8d191a2e220c32191f50e721f5441d81010866110c21448b7909622bc60e800518e6333428780410eee346c38c849509121c4c1e683ef0f9a07743f48fe51a0a20f42958e7123ea181c9bf8d18915f33b466684950912028c45748b19096333424a848919da169c65180f5183a22be1f88e728b4f001463981610b4d212e666884b1a0a0e6c676489d83ea0d32425cccd10962ff41ce8cec909715046668cfb000a31cc17a82ff00ea44b48638c49052a46a468c4777996a440c67d471d8e2e1c5498145a781e6307227ac019000a31cc38c871709ea328c07c8bfd0332062c6828c8b028e150c8f184f90a2a0fde6668ced073a03dc1fb44f5800a31cc0ca818917fa078c64543f7999a34440028c730602125417a8489183a07b41fb81bd24850ee617e82f305190d360cb81b723990d2e2e8851b07e10d26389871511e9070e0a781c2816f006405b9418817b006405e8e88857b006428e91ac8557005485a4285850a0aac6ce83d91b350aae1ef83e31ec50a167bf8da307b63daa13ec68f1f6504e6343921e80530c94258849f027100860d482450449006601088c904fa00644ac8029050a20b43c084f5115d00a6155834b069a4c2200cc0210052006418e84ab057a4b4c08a834902750af62d383b9096a119c15e43b988da0ee227ac8df11b213c6192830b0671138e37d8766804322f442584e309ea2324010871d0eda19ec466877709e2138c2e5802111a6236445b86591b291c7638e884b919223ec46f88c9242620847d788c910960aac1a5840b01c2227446643b987720af445848fb8eee50aa44ec8df1f36227247cc4b11f3523de195915691e3373475b81fb1e3123be06181e491db377442848e5a5ba062c0cc8ed48b3344442cc819703123afa1aec0e104450d26155834b06b9085610a8242857b0aac1a5840b06920af2460c00518cd1dee3bd8724914f001400681b91929228618088a0910f0e541d08d4e90c3128c213810f04e90aae15588c88fa306540c481971a691d2e7168e3d031e34922ccceab031a3b92275c0ef006d0aae27587770556175c2fa88b7113a12742ad44eb855609f446f43739ca23a7c0c88e3a869f140402081971ce10aae3bb88c9055622dc20b88cc855713ac3a582ab069e1c542eb886106e513467ac8f4f0da23d6a1b9d16b11921c541b987d122d6008427184f5069219ec7d1859912aa24a4268890c8e971d2c27544d1847a1dc2155c4eb069e0aac38a87d0855713c427182ab0b9d0dce2688961123216844a7434f89d61d2c1a48f67069e232401084f109c6) (ReplayFast.packedGroup 6 0x50c0cb810317ea2f641ef8a3e8207186c11583a10205050e0028c6b17ba300c1ef83a1159d05060028143028231aa0a1c1b9036e3052081d19f028503561b7822b000a00346728bed181e065c30b81df069a1e8c0f8882f01a63a5c63e40d380be20d202ec22b0082001438c87170e26146c28285cd0ba6181c312943500ba034c0068c0f19ce227463e40d384560c0417d822101aa064406940d5800a2f7c62d8c8522263012069c0050a5e034c0818bdd18da300c1d081f5005e0352081c503036e0fdc5ec40d3947a28dc1d081f517ed01760028c6917e6304c67f8c810fa206dc3e14041800a0c0417a81e50a0a228201fc0f303c900261f1803f045600f400287190e2600240068cbb0082143c0cb805d19ce14a4308816101a645ec1a7883d079a401c2e981530a3233a45c7810308863382069c22b000a00340cb805d19ce18442948cbb249249541cf86ff17da078c0ef80d3181d078e002800d0a1e1c5c3899007107a157c050839119d105863088005001a065c65d804104560c0417a81b503ca20cc3d390070f8a20f48bd839f17da078c63e81f50481017665d8005001a1c6438987150c4a01745f6839f06ea06d42e88fd726fe0f340f88ce90f9a1f9c7f2882f107a0fe40b04375873e1894002800d00821c6438987151fba20cc1e687a3200e01ec2e5882f107a07c428c83f919d205868fa810199c21bfc214405d82020014180849505ea12243898160801300fc115803d000a0c0424a82f509121c4c1e7805d00121894080816187e246da080c301091e0bec24980430202039c139821f1c6643dc8bf837508b50406389871502023f5a004c39b000a0024636819701e6136a004c00928ea2302004c5290736186c38c8713032e05841a7816d079a20f480391ef036a174c28c800901a7039ca3240098a02010480381531fca002424a848f09121c4c2498c1902061974221920a80bb00f401f83cf0736140430d822b000a0c0424a82f509121c4c21a83f103ca17443128469006a066c10784db0a52034c601805d1809136e0028c6d02c2305a234cbf7000a2f740cb80410a021c64389852922f60d3c41e83cd1fca401c00491ef02a606d42e9851917f2040c32e8bf108871bfc5cb4435807e00f438987150ed2189424a848f23d9017673a819b092a123c3898a8300ba335c8578e9680bb066c01a85010e321c4c294917b069e20f442183cd200e040c86591ef011a06d402e90610ba6215c28c8c5487ef0e84019820e879f51d466041e38032010c17f8493028e078c03990c902163e5a080c7130e2a031c03d403f815a00f401f8cc3020251d492a4101998600146308197198a06e4180822b05ea079c51e403f891212541f7822b015a00f400281010a0e00fc29283f7086a185c221800d19d2229c0208197079e20cc924900701424d5a221c019086a185c11580050e321c5c1ec839b170a0f3c49d863918de13e42a28c6718e21bfc3688b86886b0064002830104560bd40f387190e2e31a467181b907b218645678adb12120e3c31c93a709f10fde00c8489092a0fbc002830104560bd40f387190e2e149c27c83f718d2338c0dc83d912110fde0a3852b0a5e0fdc63e83d9127500fe01e80ad0202122424a83ef000a0c0411582f503ce1bcc1f1803f0a5614bc1fb842907b22b3c0dc8c712846316a214cceb284631f21fbc39b249249548818cea87c700f4056947519dd00fe244849507de0014180822b05ea079c01f839b24920e7c0068bed032e01d41fb83e3181e010c04943f78456229c51f403f8c2e141c00283cf001a0f6456781bb180600fc0cd80f317b900fe00287131ce200fc6d38c34879f185c2838041037238ba080c0050e2633946358cfd0c36010428781970736040437983cf207a20f4803815304c217521e7c52b0a5e021ca118c828203006467e80050e321c5c2928d090202149c29784f9028e320a080c00518d6143c0208713207a20f46788fe5200e040c37f800902a619745cb40ad807a1bf4056857f020209c424a848f215d05060dd8c02820300f437e857f0c525192056c03d0dfa040405686290afd02b62a086fd28ea15fc8e490c50c6a325c2a0857f0c0e125429880ad00ea0954073800519e6319c63f8cf5182206240fa8140815b0c0417d8221000a0bd40f380ad19e60f3c670839d17e10f3e1e788c103720ad4a2f8c82879f28f415a88c087333bfc84b40ad800a31e46628be718c2331c0dc80ac8577410c16442b5831206545ef41ef800a31d462e818b17c1040601e86fd0e261c54a2586290ec901c6285857e807b33ec0f782b5007a341465a800518e61c040388bfd031606546458ca305760fda038c03d1a0a32d438082b502020014639807119460624645839908d107be15a803d1a0a32d40028c7319f646842a18c8b031606240f742b5807a341465a8429079e00f4682810119ba32d42478493086a14fc38e83d7056a11648d0850c886b0f3c0808cdd091e124c21a845708c214348218bfd072e33b221ac46919f50f5e38b87150a7e1b0a1e7c03d1a0a32d438a83cf088210a41eb8c8b23462a149978a8088531c0467d43d7803200f468283d71a2e14f41e784410202337465a800518e61c6438b87130e2a23a45418a85218a13e468c84fb0a2a333408187ad1bc20a6434c86cd1a35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc00383e30082019402f800b0e2a2a1429780050e1a1a442b1883b108620bc86583f90bbe069c6738c6d17aa00cc0a9883300b60c3407e400b8532019400287130e2a316c63e8c8518ea04f4281860f020614a40b6800b00c220f463d80a11912025c86f8585190618cc3b440978e2a190c3468695190e1bcc5cc4065800a064c0cc8c5a80bf01041f18007007a02b40048081036e0014389871500ca31b464285030a5e017c0b990f30d9e20bc3b2883b0c0e05b2032c04107c6001c004803d000a1c4c38a852900ca017c07a90f3012e20bc62e800d18e220ec30786e723b21d943198c6a80cb0f8c2948041000e0204004803d000a1c6424a84890e26316c63e8c750066183c0b6883d1086401c865883300b606d409a8c0502a2019464141358102308400480eb18e9040e0028c5b006614a4307835881eb14a4002871500be43cc417883b23ea025c62e800d18de183c71a91d918d5025e29490f3105e20ec38987150a0605b40b9805d8c0e1b3c3b2404180ba0f8c003803d015a002404081b7000a2f845f68bdf17ee2f74297860f0a0606340b6883d200e01045ed80eb012d02863739338812f00145ee8719092a12243898bd9007205444198bf5036a0196319834b0b9901761f18007007a02b40048081036e03b407c800518ea325462e8c9d18465084281818d008307ec03290d0800f00f40568009000e3264a3a8160800f020400480ad007a001c0208143192d010636781b70082028402e8171012e0e841cd8be6812f430c5f6405da0ca025c1d0805c812f025c5fc40418d9e3254020839b2206324465081710da2327a050c495091e03bc2064007810202b401e800718fa028463f83a10736440c37f8bdf18f205c409a4007807a02b4004808103be001438987150a5e001c0068503031a040c3b286070c66157c672883d1076401c4178151181e03d45f6805f006643cc0a982992009001e01e80ad001202040ef800702071bfc0a14007872a00f405680090102077c0db80050602125424782fb0912124c0a180072206040c66b90d301de06341148c2903f6294a003c03d015a002404081df02860e6c1d08395000e332c5fd8cdb02e2078a003c03d015a002404081df0e2a1c4c3b2863307360e8400284950912001c328817107de3314630818d14e22abc5568a8f064a0f7478a41718e2e1c4c9824007807a02b4004808103be1c5438987650c6606dc0ea8135000e2fe209ac2fb05fe078c16a82bb0269001e321852f027e001438687130e2a2fdc5ee8bd117ea06342c29287107a20ec80390df105e001c0058965126a258c419815302e21cec185833704ca4f3c3ee41e3800a0bd417f8075225a420a0efc1b7000a31d464a8c5d008214bc0c694210a06157c64b883b0dfe440c4178ca121aa1a8462641b7836e51d464b41b78e261c54316876506921b3c37986e701f203c40db41d5800a140c27f8c6e836f12542478409000a1c6438a85470c0a07c40b081b703aa2fec5ee8bdb17be14ac2818065031a349a0eac1d50a0600cc0cc81e31076077c41783f918f9078e8f285630a5632220efc83b108620bc86583f900b630820eac00518b631bc638819307f241cc8fa41b7800a31a46408d03185e14e40328bf303160e620b0ccef028703e45f883a119c1020601e814301ae125424780810811050e01e944b01030204719848f092645fc3708142826b49249b24103a0ca338c5f9839719a5040603984dd0305010664c8c95072a324a004c009008201247a980090082012424a848901e60fd41b340d3832e062464040a1990231ec1ca8c7c80bb028467440418456002402080ad007a001402e80d30202040c006900b18d231ac5ee8c6303360184814802d0269040e0819065032e28f2081cce319fa2fcc6698509032a0e5c0ea41018456010438c87130a361734312944a81a708ac02080050e321c4c069851b0a0a17343038625020200346348bdd18c6300c636819b217504060db8c1317b239d460640d38456001406a810301a631ac67e8cd50c3639d2069c1030282013c00281b90c3231a4631819b00c204d202ec009015a00f4002805d01a6040c0808c69037233f2081c00517ba06e45fa4101845600f4056800900ba034c06a861b000a066c1d0810118d6140c019820f1906040c1d08a7e8207153c7198081091e124c0818638828751d422d4101845603541d0819b0c36001427e81b90202316c53f91f30c72100c60f410181aa001438981472852147c63781010d9e1b44a118c708203159441f8805083a169454140d5914e3392069c05d06de08ac00280d5028600346728bed032e140c019861710661e8c803882f107a034c63e81472852147c67480a10abe14ac080414381aa0014115804100ba050c5ee81970c36058420186391485058606a80050456010402e814317ba065c0b08bdb04560c0417d821f23862f7a0b0c01928ca1c6438b90810a3e2fe404b8e970c3608ac0c28af30dfe2fc20a1c3a1033628f2081c5f51ffa51d415982b108b5035606a805d000a31a46718cfd17e6186428481950066412c3d187a7105e21243e2824103e23a6c1e6913119fe100c61782071d2e320206ac05d0456010424a848907ea050406a8ce319fa304c30c83df15b6467c31c40d580ba0504244849507ea08ac020800501aa) (ReplayFast.packedGroup 6 0x1a5618c88ee83f31a440fc468d8dbe1d421b9c14706e61a3475c818d1e1d1a360c481971da905be27684e502dd1a2e0a381450d131d2c0c481951a6113fe24883fb08ad133e18e84ab0fd90e661bd83988423248c193891e83bb0bbc0a48145223213cc276821101e2091407c84cf065e22543b5824509e613b410880f1081603e426784e5028e007c01381dd239215ec371837b108d07760ee82ef09e613940a38017004e05149b682cb022a13fa267c4f309ca0ccc3a7840d0786172c3ad84ed09ca15e40a3814505aa133a33dc53905c6216a332c3211145193624f84be8bff1c440d285dd03fd17ee36a887505b117a61988147029247122d3c4ab0d110a7619c88750dad034e14e8eaa8013051c0a28009193231740c68c748013051c0a2800901a631a22cdc7430c1613021b9c147028a0dca2c2c74b0acb34e40c58eaa8ac7051c0a58ff08abf0c84191891c8a8f0c9446d4541823a3eda29dc25110b514e67d28535910a1e041d245318ed63f9a293c633253914964a3894b124a454c4a8451f8d7e2152286c5ab0a1a1d5c241848d1fce0bcc2c8450d85de0be47f384870b21142e0d390208a131aec1e445078be61d62282ce0f1bd204b46a24503844a058410f44ffa4c604ec25585ca89fb12d41bd867e89f31c3c25187d2880b06c420243eb85b20fac1b144f586a6128421f44db89424d42247c22f10f511a62898fe888b3118c7f14443895e0d8a21ac65d087510a6011801d069d107635d86b500810fe61858eb087ef12ac1f1c5c9019a43fa1eec6ab0cda07841e443d78b0610ea071c1a901c50af60d48021048a038e10f8fd3057a079205cc1a90172038c89343cf86a60f921e4c4b70ea10e7e255916b22de0dd49fc41e18bfa17dc02041d183a2078418143999fe63f8a1c8c395083641c48c540ab812a02ac887415189ce0b2c12984e909ba05421bac31b279636a47f385b30081017e2a28fe70b0e017a0f3c1a90b020bbc0f34363893612fa065c36301960fc21b3c30b1a1a3ee42b3435989720f242fb840c80d701ac22290aa84371b2440586c2809f013c1f6836d0a3e1cd200cc01904350d3e00c8d32869b0064927434b80324c6a1a4c019284d0bfe00c92ac85f70064a0342f580323b1a15dc01924d509d600c928884e70064470426780321932131c0192785022600c8088848300648924229803217ea107c019247d081e00c8d3c83e700646fe41e38032489a0efc019264d039600c80e483ab00642ff41b98032370a0dbc0192595069e00c923c82e7006481241718032213a0b6c0192429058600c91ac82a700647f64151803248b20a1c0191605050600c85e8827f006491441358032463a094c0192309040e00c919481fb00648c140f580323e5a06ac0192251025e00c908e81030064840405f803240da020c01909f100ae00c802a807b12dc3558750806709241114029872a40cc332400b8596405a003c0330052001c00580ed17c60e846544033807a1b2c003800b012e00cc040803d000a0c0417a82fb0e261c5417f86e50de20b041478041043e31dc6128c8f03e6295c52a8a51148a291c524849f061e46ca020c495091e1c4c38a87690c5a1032014c0070016025c0198a7d0e2a001c005809700662a143898a83010200f400282f505f60bfc24f84b1097e208c7d880290d0e0b04530918115021bc4147805e80531c54003800b012e00cc54284b10e262a0c24f84bf10423ebc014830105f6087439e93ab149500a6003800b012e00cc389871515062a14020822b14fa00a453440418e2a001c005809700660014542871315060c0417a80e903ca28f402083110b2629f4056c49f09621dea050c4a304e9025e0408007012e239c00380812896025e17d82ff0a9e14d48cb407180920d9a032c775058605fa02fca591f4a29e2019c0050066317a02ec78125b500ce0c68c768017002c019803d000e43e465540338016001c01e80050602125438b82f509121c4c019806500be020437d92610c5e079c647807117c6025c02e911707de32a405080ad073a3292056c71315022a0c51e865b03723422050c00518c231ac1ce83d914ed025e002830105ea079c52c8a3901aa0e741cb8097037231842988c62812f33142988cd48103001c655407197c600140ca8c5e80cb001417a82ff051e50b43778065264a01c2032c4ed0af9017e377939a80bb001462f8cb304ce30e2020c0050282317460381bd193500ce0058495091e122424980f3006645248004033807a00cc37d846c8067001c01e8495091e0bec17f849300821b8c01983d7057e116474b90af0afd0106076848f0926116c131827280671b8c38e400b800e32b2004c005032e064462d4007807a001438a800907c6001c28184fd03aa317471a8c6a800f010401e8009010202b40db800707c6019402f800b0532001404b805d107a20ec803904d014231c4019815304c20b4437f8cf68143001438a86e701421b1c220853b18c600cc094405d8a5e1c4c38a856100ba479204bc3e3007a002404080ad036e001c020806500be002c38a8097107a47943488a84812f03f407a83e3007a002404080ad036e001c020806500be002c297813f200e025c86f40fd8102001c1f1804100ca23aa07ac081000e0f8c020806500be1c5434a8a84812f00f40048081015a)) (q (ReplayFast.packedGroup 6 0x225a108c1e705ae00fc1b981491016169c3b34025813205240a28fc8801322540a2814b028e02646978211001200fc0f38373002e052400f80250aca0b5c07680f3062a0aec154880b063e0ab43b385a70956043414387352696189429280850abe0c243c2455f803e005c049814b123e20dc1d581d88a4b052c04c81470a4a236c2f4891f0abe23c22f4c14b06120b64467874b0fc60cfc25087ff242625722b2c1b503ce0dcc44a81450296051c04c8d2f01da159417780f30ec200fc16586ff09e6139400b8027022a1a5c2e9836d050a22ca2b2c1e7028a225404c8147003e052c6978373007e1b9c37f801701260eb61cc86d0842322540a2814b028e0264697803f02920cb48df403f807e052e42388aa807f079c1668315013222540a2837303ce0b5437e81471a5e00247ea80ed007e1d7c9c18332807f026444a837303ce0b5437e82cd028e05240a283ad1a5e052c189803e8297052c1b981e7112a0b5437e85650bd2051c04c83ad1202244c482887102d63ad43078eac8297052c1b981e7112a0b543798145059a19941778295021a1bf42b285e90422051c04c83ad1a5e02144558309066e1f7c3ce81308ccb026444a837303ce0b5437e8009059a005c0a4801f004a0aea2f4c14701320d721d6c3ad0d85159604c8149028a159434a88968acb175c1b981e7112a0b5437386fd0dfe02640a38017003e05141d68d2f012622ac1848665066e1f6c7d785650bd203841cc88c528da1d0c46d45e983ce21241664565803e225400b809906e6079c16a86fd00120b3427984ed02920094302874d05750eb62b2889483cf0dcc44a8099028e05142cc83ad0c52079c3618565908e08ec49843ad875a20fc0f3c099028e22540a2859906e6079c2b1c6fb1dc50eb604c8147112a088c076856483cf1b1404c8147112a05142cc855306e613b4272801f004e15e42be88730c5e18a42f4856326f2079c18f8123112e15943f48239075a0ed422e87f28d8b02640a38895028a16641b984ed09ca13dc37185790c5221cc2f49379065a1b12439c83f0fd3225404c8565028e05142cc84ed09ca15f41d9838d06e615e4314862f1c7a3b9c7708ee90fd23b7241fc847107d21c644a8099028e414a0cac1951a6d213e0c78d2c86e722ac1b98847908e2252424c0170292007c012871506620aea423c2390d8520fe44a891f045a1b0a1b9c89501320dcc777883f0e023c2241fc895028e02640a2932d06e613b4272857d076a3c223f9c93712661fcc49548378132051c7688dca8abf24dc499868f125508462af82108a8f151c45548358f0229ca315cd991e7a0f7c7aa41dd818a4b820dec32111fd026644a80f901e202640de862b02de051c0a281dd10921daa315c0f709da13940a38017003e009c0a2802526da15e4377834f01e207740fdc769022a169a0eec715107e077441b824c83bb0774126418b9d8639840c58d4c837b03e404c84ed09ca051c0a288450af207ec0de8e6083f707ec276809909ca05140a388450af2062c0de8ec283f713b404c84e5028a051c42285791a9a06f63808870813303dc3158099112a092c124883501f207ec48081bd124120d607c88468c57225407884e50786031425490ff07e2189c423845f081507ee04c889501e209242728147028a03e44238845106a18ac205884f03f6062c43890231d85026607c80f10c5a18d40a28895028e4db4a328249002e052400f8025013221cc16a82cd0ebe0ccc15d40998c661d8404c4873828a051c9b680170292007c01288730ece0b5c19782ba90e705140a3936d10931bfc9af41fb828e05146e28e3b109207ec4904871828e0514432ced31d2a062c6b2485b894a0fe204cc09905ad213e0a381451db63a940c58d6c90970c4485e85a51af906f60a381451092212c0c58ed9037a3622425cd1d037a35aa424c00d1b0e0f7c7514847828e05143198631108b239496e8e3b03263a7a41fc14702920cc45ae483b8e2a0cbc7ea483786323f5241ac147028a4b7469b8d210c5607ec6b648338be24ada417cf2b1e9a0e6c79d474b924e254c4ab833f12b51a2e24f83f88acb051c0a2874b0d1615923f9c68f111639aa3f8c15705fd1fb612c91468fd30f649a0860b17191f56353825b05851c2e38290570e151f4e1238fd28fa3127c32d8871103d1f3e18e9424854b011c740410b85620a9408542e5862208f49478724857b12c45ad421f9b6a0fca07ac32d0352087c0bb871306360af417280f4857b0c6c389832d0352406415e47cd896e1aac3ad83310ea91f166f5812d1a8d1f0e2de91368f5b0c1c3e742418596090239ec22f0e791a2e115868a89ff123427f41d1800a0742065c4a9019509f6258827c86d70e6c1b546cd84961b32286c75d0a19141e198850688530054214467d859619f23d1c50f211906e617c81b8840b145c1024793800a316a3bdc00517b91dde0028c5c8eeb0c349c547658e264aea0ffc71103fd1d5e18c93dc8e9f0c549c84241865a09020f9c4b503e51cf6191915a86975034928430183c60d2a133c32f04cd06de16581b683bf0cbc0ef41b9860206e239dc4b7083a1d5238ec25b0c9d1c3625a938c8dc31d7495a46df928212fa368c14727e11b3606392c48d9718fc2cc86e71fc51b2638993c88d87225c0a4814504561a52350c3310605) (q (ReplayFast.packedGroup 6 0x206a40cc2df10311a6e16f869a90730c8c4d347278946198c39348378cde19dc0a547758622490223ac30b06460cd43ee870f11fe167c0d28b6908ea1dd241ac49b176d086e92b821a90130c844e847558ebe1d52071cfd303ca038c12d81d0900f155c310474b862e164c394874a886b043c21a47f3864a08dc9fe47918ca21e423f4cd0d1fbe0d8a3e0c57511111d9690182628eab31942f886a3240604d4108856f0c6d1d2e14a814d27310bee17d93468e8b0cbc35f84f28e7714540f0422984524ffc0f0472d8d5a446c24586e3025642c42f585e501321cb401246e384b646e2368c6af0d4a0092362c3251f3620d444746c38eba4fac94e4673865e1adc3ac459b885649c22a3c5e50a1914d635f85068a4b0dec1e1930889e712e42a340cb89520f0c25a84fd0196125c06d80df085a007a235c10d0b4d0d8618c80c302750d1e29a93d686871d7c01e41c7838e48921a0c37b0e861d042eb86870a490b8618e82e11eea13cc2d3405f8e8a017a12ac5130a221f3a07ac4b909561c4c3ad81e322de45ac901804f0cda19cc07a81e10452125c3a884310dba007408385a701d203cc1df825485cb167c17242e7a7a60edc1b0814a85bf0d0c46382df115a127c17342df91ae0d0c46384b105be04341a088ba85c3014c6f88f530f9d0b7e45683470686231c25882e105bd0d1e18e869686830d041a3849b08d60d8a279c3ed0f9d0ff61fe846086870d0c46344ed8d7e166c399434389da23441a1849b117504a625b8733065e1afc18e880b04a641d416482870a92085c140925f02510d0e27684f311ae0d0c456459b87f611821a1c34311ba12dc2cd88cb0d860b6411b823d11363e8444c46c3863a0d041a387dd0fc611543ff84c3082e22d434b90a11175166e1cf875d22aa319444c916f11361a1c328822f0bf50d0e1a188be89e7234445684f31175151e3aa87590be21db2276c34309da237445688d7118e166c2a388bf22c2232a2a3c4170a8d166e45f86ab116a07748b088550b26232c44d859b046e1a2a332d0bd045e4f8a276c4ed0eb623722f4c10d0d2d13b646e88bf088f45bc8b5851904510d162f5803c85d303846b742e789620b7a170c49b093a250a16fc347068a12fc173882105c20b7c40342e7868e0d1436f82e705d221b21a1c3431175013e18e84ab009e169c029921b06da146c3e744378df21bfc3984343918e10dc259844106820d0c24d84ed0bd232f465b84650756111c5f245e9886e13b424d84b308820d0c2f4846519a2117c2238bee8bd310dc276849b09660d0c2f48447897e0d041a383431042208c4088455088e04b421c45e98bd233441d88be88bd30e8c1d38bee88bf01d4a2d845e89db126c2598711068e0d144364437886e235c46e84a3068e0d0c46384af0bd2110c44f88211046204422a844709da045c08e88d10cfa229221bc8c711ba126c257844106820d1c1a1866522de45ac3288519086e20244088447023a0524452466589360c742558341068e0d143ad836308ce20844118455087210dc086865102761f3c1f68cbf197a201a21ec10f087913b61a0834709d910f632e843c8c93128c1fc45e986820d1c7d2866320c5166e191889a8acb196c2528f148abf19443e7454786820d1418584a50b3a1f048904009848a0022292d1512615142e2ce83f889ef1aac7f144f386820d1c32c84a320c64812276c659094610da21ec43d08e210fa263c12f098e1b52272c133259e0452266c4b925a910762668dfe839f094c0e7829487bb08fc16c42098412404a1d6c1a9048e2f121cfc5bf0eba45aa050cfa50142220c23b87ff06c50dd618c80c30fa50dce9de8b49177a198c5e7434980920ecc7e84301818a0c7425585bd26961f0c7bd83f522ea12440e383a308c10bee3f187ff0fb63ebc19284b1093e166c34542bd866209142c042bb8b3a216a07ac5190b120092004c00901e909d6004873a84e7002428541e180120782133c0090839017e004805e84c700241ba424180120e7a114c00907b905460048150817b002405e40b7801202da00cc009003108460048300841f00241a4420780120bea0fdc0090c9107ce004827483cf00243b241e3801209ca0efc009262906de0048266834f00241314089801202220b9c009048105c6004822882df0024107416d8012081a0a9c00903e5052e00481e2829300240ef40e5801203920a3c009036d051600481a6828700240b94141801205c209fc00902d904d60048152825300240a141038012050207ec009027d035600481348133002409440418012040a01fc00901f900ae00480d4804f002441c40258012010200fc0090055005e198832f030100260f3837300121bf416b831500120dcc0f386fd029613b48e4814905ae00fc0b7880b0ece1f3c3288287042203cc00b82d900ae24ba00bc00906e6079c37e82d702de154c3ef877d0db2015c4af4009813222540a2814b028e34bc07980ed001200fc1b980170eda1dac18e883a802f005c01f81e706e6009c16581fb06e6079c37386ff003e225400b81450296051c04c8d2f012600fc19783ac8013079c1b98009004a1d7c2a38761007e0b2c0a2809902921a540a5809909e613b427284f71206243c483891712360c1c34582bd0b264a9a012c1e7112a0b5c0a2814b028e026469780f3004a) (ReplayFast.packedGroup 6 0x175c97588bf13be279c4f484c31046209c41284550efe1e74492898713c212ac06188b30b4e26d4086883f025e109408b84ed0801076625b81d90be21d742a3929d18ca079e28482ef03cd07660ec89df13ce261c2d082310452175c3b84229845227a43ad803c845308c42d0849d09860fa43b88827104a028c05385db0efe1e742d3933f0c4204344ee855702620dec837840b01e23bd20ecc22913ce130c413877f03b2175c49f894083b320943be879d139208a44f484b703b20b4406185a7021a04bc08b85550ee6118444e918c8ee71dcc86d8ebc8aab1a1c35d86b50daa17642af41d9904a1df43ce822913d212dc2aa80c30eb2169c17c810d02260444835812f003e045c06f838903b108a63ad82288aab1a1c35d86b50dae1b542ec85550ca22774a2c8487261525064f389e91f9e25b249fc9e7046a25b2445d31d0696222a277c3090bcd112e11b945087a710ac248842526120e1c225809919be3d8c1e98f7e83971c4c3b5916b22de14642e784ef0b16072a49ec5bf04961d8431d493b86124b6a49cc22f0b4a1a2a49bc30b0bcd24d611982d8926708bc9b14931847a5142497c5550dad1cbe18b86790e5d24962d08924891f0c24247466586161992495c0db03e524a69a7843890b30c441188858924f092c2eb91fd0e3d0fa641188270ff61dfc1f4861d267e0f042eb930b13b92496118861c924727244f488ed896223b2490d31d0cee009244dc1f30b4d059e2fb90e1041d01360b38051009a169a021c0431135247e37386ff08b9247686d845a830f1dcc0c3933c8ccf4c74475888b0ad2199a48dc047077301141dc92f692333bbc761818f1a99245e47584b51d2e403c15884608adb01241b64381870215b42a8455b8bba156a0c3c773030d15463578550920f0dec25a92b1120e16367f9858c8337066c0c78ed491bf498c06688de922b18f431d840b0a220dec1c3857c8c0b161c29e86230c09244e28c829484db244c4e28a15021e19741364913903e1c7c32c89ba88031c54200490f8a224e7a486d10503d1242e25b873292130dec48589089207035c74e43838856240a041c3830105242e25a8907081610247f9846109da1b042c64909896a102c7f990f508c1241e1bd887c920b047c3f649038d721c7220ec41d1c8a3abc0c68f0292030edc1de80491d2123f67a78d4d03263b0a47dc4dd1b5923d679c91ca8c233bec30b8f850c223e2230bc60d0c2e3e1a3d4c7a903d123c63b9909908b923be25a84630aea0dec31e863f27a617b409a48eb8ee6450474c817f229e4b92469c8d3134923a625480cd25c6239e7a98ffe8b1b163430248e592fe25a4470c8f712f1229e24288a71afe115a46fc1e5214e23760f5851d03c9236e0bb81210fdd236624a930b000d235e24f849d1621234e4d780a11335097e215825f25520092114c22705ee00f4355822891a317f428447658a1a3fea114cda904521d92467c40b10fa0d642fe816d041e166c2ec48cd876e01241de48cb896e455243cc63d0c7615a409a40e5a6ce0392040c2f9035a21e4040806883b312dc23081d9090a10ac0b685fd0bb25162464c14b070e20c2463c3250642276a462c5c724992306253820e80d714dc03548bf896e1d6c88d4535896e14d2292d0e903d10b9e23184b506f615d41738524889b26d44f080a113d50fee1fd844c917b0c6c2b686ef0bb21cd2350c71503521a8239dc37b26164af439d83bc8f8b1f1470848bb80ee3fea45bc5f11e4922d67f9846089db12dc27648b389560c640b685fd0f9e176402f859a916326d44f5881f13d122be090811f003d22b64d289af240a26b2455cbb3166e02845d046a58fba11dc22a883e84c712ac35786a504c5229e2428e5e8b23164401248a584a60b222e3c5c70b6a0092451c675050122861f891ff07e921e612986c1069910ee32c843a86970c647ba834a8de31bc437f82908db71b6c373829084ef001413b43ff9abe0dac43c8f5c87fb0c9419583fe826f10b412c83fd026e451a3bcc485085a1de244fc56d0ae6009244cc3870d5e1172352c6a50db62262050c10f01412276248930a913701142d348998bb21f3a44bc42b0c9d225623086870a991f4e2df87d2911704d4108856f287922261d289c290ef45bc3e785bf0ed521d6231834090e7126c24e89fe90e328d43f58a2e853f05ac14f486d8cc619644e147a58be63ed23a0c4b1221a197441088231f5e11543a093bf244106560ca8e3a8d5317b431e450d803a004408a402380460c0c0d980130229074e29e8222820b06a427281050d91008e011810503a501be338803f02964e3c98f837d01ce01bc20385a7079607ca1d6c761063616fc1d687a4897b17c494e8c652406143417786a3028202649f643e7893a0d4c25e887707cd1326184847281130c743ad916f0b860224336816f0d521322424c4ab108f1d6c3b2483f8cba043c91045d98b8a16cc012426b8cba043c13545978bb2165c30e464b8c961602266c1a90e2a0cc42f983030b022cb43af84cd0c970ae4325937c8d3713846fd465b8d36196c41f469b967219645a1461f8d36176c295861e907f198c5da40d18e2a0f0c42a84b901a2125a41dc33110bd1cf62d0873c903b128c9eb48198e2e406234fc32514410b7e34f881d1031003e16f800e902f0b7c40b481b85be)))) (q (q (ReplayFast.packedGroup 6 0x1fb405e85a6826f1c4c1bd84b5049616fc43b81f7018607a414285a7041614840288df91dfa1ae409b843c8087079c1bd84b5013a0ccc02184b123021b7c18482031309010e0f38333013a0dec25a89b113b60c7410189990612069424786df0fb611ec23e8577049e09444e3806f00ae0214021878505aa04349ba4203863a092c2df887703ee030c0f4868125ae169c290825f0a1a3fec230409f8102105c20989f7013a020420b809f1456105c10146a58e8a28b48bb8a2e8407080c348ca2d2806284204fc081082e28ac04e8081082e080c24e809f145e26ac909882d0f0224d44bc4203864626aa04fc09d0e260dec24e8081082e12d44d5831d0d220cbc48585d70bee1a944c98309034a08bc24786df0fb61f7423d847d0f7e1dbc101824f019e0c0c204809f03651a9648588b31422270418383a50d4a1b7a348c9d50d22264c18481a5045e123c36f87dd08f611f43dd876f049e09444e0805f80be036c06f816781d2226a02fc04f063a12ac1bd92b106b217f40b3805f0996083c1dd843d0e96023c7fd469193aa030c2d3869101b6037c0f989c114220e941288fc504d51a4618e84ab06f64ac4459805f0eca10f2342c9a310d2282419186548ccf127c32a465f86121b7a32ac30b0dbd1046191832516250ee618386de813b277c040809d08262772145c24b0839027604e80771eca267c4f689e106560d8c8168874813b0ee42088081013a0a2c4ef8f65097e20844118faf1f623d943b389eb133e27a44f089ed217a0cac32c8743124e261a04ec37b01020a2c2f888b725624c2c04e83b9089a45cc18a81f301d204ea03bc4b506f6118c9e986ab09ee488c8a88399085a4c2c03b85f7113e233406d801e8bb7146c31f43b98772277a21ec4b511690ee60408413077227720fac76101aa13a426e85690bda07d40a943b9877210f42d1c761098110f621e849d0bb63d942d145db887a27b2037d16b0b5616dc8b784b5009e01ba2d1c4bf104a1e741bd84b5133e27a4195821d1476460434385d713924c2c8b9849108d61182243d31d1bda22442db8099090e052c99044cb862e00fc39844c188c60dec8b7804f12024af436e80ed073110f60f383b981020a2e4f3841713bd07d6078863c810302040fa83b9051610f2223c59d27ad10f646b89b114d626ba1f0c6710cf2054a0fbc0c310ee092c2df81f685170ee40fa8081134626c424e8325096241dc2608825105a1e743be8781074a266c14592d306ab26ac1aa82d885170c5c4d88325135a51442f3869104560c244ce898104a6030c43b85a70ca20434143828b0996131a1dcc1f5133d0d2e1a9843c83eb21cc1a581f507720f84258944d0982177c2f0882d0f0224d425884c1105a1e044118fb120ee0b7e367844112e225f44b9889327ae4b642b386550b460b7a1f0c34b01020f821dcc34b03ea020419183b9096213044168781091e24d41d288e525a61fac4c143b98e360ee430384c3105a1e04247887113310ee6261882d0f0224d4472434b96c6111c195902f0bae02047b284c110423ebc47b882308aa07d44ef89e710ea277427789eb089a02047b289df1056261c8b9824b263a21e402b834b0126199c0ab82cb077113be4f0835325a626d408792d10ca210fa223c08113d907d643981f509de12c4260882d0f0224d422384b1098220b43c084f112f9111e0fa832309de12c4260882d0f0224d424785db010212c4260882d0f020e944bd84b1098220943be88211f5e51342eb871128a22144115861f1306262c22389848c3f16fc43b87910c71176e25884c1105a1e0449a88e089df02040fa83e1a8a208cc4bf43d3926e28d20facb6303e907de1f085a683eb02047b289df13da0cac47b902f13ce175c1e989eb0ece20ac4c3824b1e0218f40fb81f51ba209c476543d3810227b47b284c1104a1e7449189e9205e175c8b989df0e22111c4da846b096a3a8434389e1009e043c1e9891d0e8111ae08b811f025e02f42354447a2e612ac38984b5009e0f4c24b83cb113607cc48280bc83b31d6c2234081810207644d1832309de24dc50444efa8a208dc1178a05073e262a0ecc08103b213bc4d7830b0bb626ac2f3832125d626722edd1212516220a277c4ef09861d741cf882d0f3226043c0893b133913be4d5945106ab08fc4b441d981020d540ec916103b20c8c2ed84ef126e265a2edc3230496176c119874505aa3b822edc93712f9165e19189388a130c8c22584ed926e28b21aac08106aa13b40f3c5f10a8e1d7425b83c903ce36c2276c44b132608bca28435581020e7c0ecd451046e08cc4bc4081933e07641aa84b70e66175c97587450e2a277c4f589e710b2261c18c844d04a60b2c98e880b0536020223ccb51217a2b121aac1d90822277c4f583550be2130c41188251f621df485e8229130d0d560ec89eb13be279c2ce8411084a1b3c355850908f227842618823104e1fec7d8877f07ca1c7c1aa865509d914260ec841113be279c21286ab0d9e27ac2ce84c11046209c7d8877f0e3e278432a865f09db279c4e488a90e6e110449f85970c3e23ac342896c884b27ac2ce89e90986208c7d8871f0cb227821a1c0c301f508a612584b7068627ac7d888b113d20c4c06189e124ca1964343871f0eb2164c6d941d9933e08a40ec43e98abe1b62114c4b70e66) (ReplayFast.packedGroup 6 0x72e02185351eca12fa02fc49d0086208c4168fb10f02072c02f844707ba25f40828967047a0b6202fc1cb105a1e044118fb10086017c2488105117e13bc18484f1276228ba278c2490f2113be4c9899925a613ba248c491036a0c242648535276213da248c4f11326051c24844f18a6a10944cb84f109ed1096124832d063206a40618fd311ba206409a81032555017e0e5882d0f0220943ce88231f621f1c02184250a3e0024184853500be17bc19c82e32762271c1358a168c434eec2d3405f820a017a2f7c889064a28ca28fc105132614d402f899909df4ee44c14425893a09b4264853509ee12c4192865f0703199c4cb426d865a0c640d480c3048a1a547e9814d000a07442c98fbf049e4f5c1368a308397209c3bf88231f62010c0e58417070210944f58105130e16844b6823b0c3a18842eb855908d71b744ee4425a17a44844c3830f028e26d21c0c0430396181c0048380801f003c3c14381882e10921bad0bd130d072e4118fb108aa12744f381cb069603542f78179070213bc4ee434b93d642f44c381470899072e4f388250f3a208c7d88455093a27a40e58987217a27ac02f89b50bea278436e834b13b9017e18e84ab065a094c0e7860106ea083c04c842b0d72017a1bac32d0bde1b0401988a501ba11aa0e5c249065a06a41ba86e30d2a074412988b081c70384010c32d063206a4061824501c60082004c32d01c2147c00481ca841b12ac8b5820d0995041618e8713065a030c1228fbf020a169a3c8c0d50ec217bc2b4863c839f1c4c18e832d04a60c0c0d78601095605e40bb820f007e226c0f985b7039d185e12486168ee704d41ba47718352483413b869488bf030c22f47658596399a3a0c9e7242e3fd47b247338c061b72396c75d11951c7e4f5882b130d1b8e389832d03520c6c22f8009017e02d406e801f2006241236ec0e12561168e24e8a2d13b2168c51846d98476201a30cc61913f91a164d988511385187e24e84be8c3303842fa92b08c2f03842fa89148bdb08d440345a3882e23b22bbcd0b10a1148e25a837b0a464ac22aac463073115160a5863a8a4708647d392448a431fdc40d40198032081a27bca35217a2662264ca2d217a264a25eca35138e4ed45174491945a27040508a10890f16ec926447d8a924a320fac59d0b42265a04ed439130102067688dc71b95017e01f927080870274021808100be282c2588684813f0c241858ade81030204021809f22c201dc16f409f813a010c09b805f013e0c2c504409f86721f747d88a09140e34344ff405f813e07d402f447b8632237a055c62911e900be01780aa80870f3402142898c32185a13bc28904ed11a623184f688bf0c6c3e943ada59a0eb220cc75d09790e9e1d3845e868b1d7c1a244118d4e1b8a120c75d0e5907e636e846882a30cb40a841e7864e07e20ecc0d50481027e021809d01020764208809f03ce11ec23e8419140911f65c28b810bba238a23dcb8b08322ec20f3cb0b08322c3a04fc1d900be118c04f804f01da4af20ecc1d900bf0274021805f03ce04dc0fe43658936132202fc0810086017c16fca05083227ba02fc09d008604dc02f81e703fb21cc50584b10dbe0c24183898b03ee26e202fc043013a04dc503805f134628144398a0b0bba28ea02fc37b00be242c2fb831d096a268c502887313fe08dc16c87dd0fbe1f8c22a877d0ffe0d8c23b8435137207f440581b3248a515a02fc13706f6268c50289ff046e0b643ee87df0fc61eec22a877d0ffe0d8c23b847b08fa20fc4dc81fd13160c240d2876f049e017a145c0db02cd07f606185551166169c4679173125504de19189a28087020404e8043026e07f414583650826458403789a1093a484c4168781126a208c7d88a3b0bbe178416f854c86cb104c8b089fc851702740218081026e07f48b0806f093a104c3b0848713fa484c4168781074a2bd451d92130bae20b43c083a5091e24f455d425f8bda1abc1c3836483fb105c20989f6826f010c040809d06f6118c03b81370aea0edc466836d0a4613742d1846306f6499c2ba806f03fa12c443a888d111e1ffc3c08363134a24d44b941fd946a26c42cb808f1332060c145897e826f01bc20b8463145e12c41a0888d0ffe0d8c508409fa562241c2a2839880870204209809d013e010c4fc813703fa27ec8bb89fc83fb4bac57e89fb280627c209bc1e700de12744fe84b11476484c36f85d7104a0c243be89890496187a021c09f013a010c0fe8203026e1274519896f1461080e19189ac826f17c4985837b096a3e9c97588b7092226b4518859722e604dc4ca41fd83fa01bc24e820322ee484c4d7882d0f02082e49a897c840728d4a018a1683fb07f418f832310be234a0fec5f122e64bac958837b096a3e9c98588b70922033c09b820306120ce43ed87dd0f7e3ec445690bd034a08bc4ec81fd02d625f2101c9972806263209bc24b0632030c09d8ffb08c21aec35a8267026a4a0a021c043013a027c0f3806f093a28cc4d69213105a1e04247888903ee2652021c09d013e079c021806f86460c944d84043813a027c1bd849d096a010c0378a3b2426175c412930b22e61e74248846b112901be24e809f013a079c02189b1142e013c09b89990612123c36f87dd0fbe11dc22a879d086a271c0378057010a023c3c2846b021a)) (q (ReplayFast.packedGroup 6 0xce41858a1e892312742098935153a159c532444d8962113424887e30ffe0d8c2128b1489230c9419c830b084a2c72226c49d12ea24d4209c7e30ffe484a1d6c0a307aa186219ec05700120eb419e8413093a484c4168781064a11342f7849d0a9a1a644e089b3082e23dc082899a889b12742a6868f13861fac2ae83091305104e19e89bc875b015c24e9213105a1e049dc89c5093a0d3e185855c86970c1c11c814f27320bac134433d893a0b7e183855c85731a643ec429d80fa049202bc9ed00ae002414e84b1093a279c20b89e3097627249898820853b015c258849d13ce105c25d88211046209c7d787bb0f8e1dfc47c899f01c200844c3871f0b4212ac18e829d12da05c44da82530cea23cc165935482e30c3411d814f02e2070405182eb0c410a760708021130e27a410ec6d912d905c611d81c280bf42f458e4057893a002402f805722f2278c25f882110463ebc7d88171043a2b3485e84f116fd087642989c909e20d2a02bc05f001245e424e89ed13c612fc4cf88230656087422a8fb114761a1c34c85d71392015c4c390bd13d64b4496982798ca226d413bd3d113c1015e1258319018609dc165825325fe09e406f80db01da0d3c02b866f10f109e620582c701f63a5c09d921d058909de3f5844c8447037c0b3c08f01f5017e24e800900be45e425f89e3044627b424e84bf10463ec44108faf10a627a44c389c9105242f42eb89eb0e260c7413b8229039e06bc01980dd02cd09de24e84bf0d1e20943be89b50daa19744f0422390423ebc0b8c42528e102e685e898480bf12740049179097e20847d789ed13c6267c98089e880871c2416182c10ad24a32004c00900863fd402f8a0b00be104c05c84d10962017c209817113fe126c36f4171864a282a0aec6b3065a0c54165815104a64c743b288db0c02009408f817326ba057400f828f035e09da05cc043001202e43e687a51f6a17e41a040b9808606a40618319048a07ac2d180090826017c13c81050b660a7418380e1017226e498e889b004a05c4111429d89860ce43f187ff141612c41b189fe84f30ae40d480c3063209140f585930ed20a740d480c3063209140f583410b0e139c2768005065a1acc181858104f2090c381870508c646d215cc1a901860c6412281eb0b2610941d6829d8986124204fc309060e2af2004c41300be010c004809f05720cf414e82df09a30c244c542df8986179c16f8a0a867b06a41228fa1018612ac3ab88768573027c02f80090086117c14e872d14150a7602f8413140e262c19e89cc813f017c209800900860ae45059211096e130c12485070be61a1c35a86bb0ee6027c14e8a0689870c844e6429d853a154c31c85930923464c50442b989620c940fec6671411002602182b90012010c02f85351416010c29a82b90826017c19281fc8573104c02f84910eda1e6450584b1064a0ae404f866709be157215cc76d00860cb402f81a9048a0c6406184ed0b460d040f580052552161c7df86470b020ae4121932309a222aa248c41300be010c2128535013e282c434855c8827017c4ef42df8e660b7a19ec30910a20cf49d842a1861a094408793a884c726544cb881f130508a6196908480bf010c02f822904c60a8424884c30826105c39989f689230cc425b82490a0e17cc34384c3082603848b2885f0dba05a44e587ad136d0a8627b849d0921098e114805f0086187c1508ff504c50d0618c80c3048a3f4c2d185ca84c720847d788c704c6104c20b89f7145e118c258834084c720b43c088c7074a208c7d884550ff6098c34283dd14e6259a342c9d51276264a2f7c9c114e6260a131c0e1093a0c6406182451fa602e42d1859327ae0f94131931d113605c42ec822382f6088a131c24509da030c2d3805104c612744dd8efd0bde488c1a989b687cb28b41e9c3dd12f90a8630f882d0f02208c7d888210f963ebc114805f008603841e98fa1054251447d4841713a90a8642a86870456197c8b292db02d20b6c15043d3893a1dac46383a507ca0f4c20b89d51456460451743d381c20f4c8b5916f0a3219c40b881528cbf275411e89848b470c640d480c311b913b60d4869487a7231c24e84ed07a6111c2d1461f80be11ac02144ef89de159c7a292da89df261441589d888d717d41ba43e58d0a271a114c04304520f943a083e50452010c3d283e79eca0d8c4f043e58452017c4e480431042208c7d787fb08aa11ac7fa89ed1eca0ca43a189e10086175c36e89dd06a63d944f38417093a13bc2f789870b420f9c1f280a308fe186685085a68bdf0c7406182451fa6169c2c9810d125113be02185d701c23d944f38417089a1c7c98e83150352030c12288dd02a511ae3d289ed1eca20847d789c906521d0c2eb83758492038489f422980be010c11483750a3e279a1bac04300be08a44e489e9093a460426189ed082617cc2354229939227a44108faf10a227b4412877d104608a44f388550c061b74343892f13b908a67d8849d119617cc3ae822903970dd44f5405f8086017c0e584ef1fea13de30f84b10a3e28ba0e5c1cb00be13dc28fc417098513de02184f709de002227bc6a509df127429a84918986104c90986188397017c02181cb0e82017c24841cb80be127402184ef03960022277c49d0922279c3b684170f323d9425d4491893a) (q (ReplayFast.packedGroup 6 0x2c72053c09b014a015c00487551092051c24e84af097e20b43c088231f623e84053811a828f212424e87551f42065c0a387dc832f0f9454d8a1f06ae269a0a3cfb11436111c50f411b9356111c4d740a7893a12bc25f88231f6224d44be844712f1026e0528057093a002404d80a7023612bc25f882d0f02046416c8147047a05661ee8966828f264c11c89788237046450d811b131d046618e84ab0eba17c43618fe718ca191404c853f0a96210431e40a7863a1c5424e839f023212bc25f882d0f020b641158159028e06a419880a6828f0e7c1aa41199f42286c4d384170895026e0528057093a00240cb84af097e208c4168fb10f02046416c8147013a2cb40ea876d0136098a0ead0bd047225f20a3c323091e0e0208cc49d095e12fc4118fb1028e1db459688ad0646199c08c4147863212bc25f88231f62051c45682470999065e0528057001207540cb876d165a20e4105841715ca2f1c2cb8b1a832f002402b80a503aa065c4048a1f2836464a0cbc5f109720cbc33984f310be1af410680e122c609240dc803308160b5c0bb92970ae2061428c851d08ce3b8c7a18f3f1cb2196c0cb8a9c841b287c4d38597131d082ea2885e706162c7411b8bc683ab28747d08839143e500c50641cb935608f44c04159895e12fc4168781126a08dc4bc4147895e12fc4168781064624d4333897c8237105c4984119945a105c28440c980260044064889a814f1a84301864b10a9029624e8057014e04649b584ab02b2046c25784bf104e1dfc0a380a4823712bc25f88211022151c3ae84cb09ba17ac13983d08233051c00489e3093a12bc25f88231f62072a053c14700ae12740ac84af097e208c41384550efe0754105820d014b279c4f48987082e168410e400f8b42439c11880a3014a029c99f85a7021a04bc098811b0232003a106c75b04f245ba105c1d502b208344da41d582b2015c00481d5063a12ac3ae8fe70b6e10640a4812705a249d44e441d5893a056425784bf10463ec441087cb028e015c2f8820b0ebe4a6c94e8c65136a11e418f86870a81056600489e2828f051c0ac800900ae12741ba89e3095e12fc41088230f963ec425e936b13d60a7c0d48331048a168c1a081d509ce447214fc9c9023a267c4f3912105b625b4193829e897b127425784bf104220441e8c9c913c2047490f869313d10dd624e89e3095e27244f084bf023a2084408921f0d0e1a4c91c89e8867b1bfc37e935e82b3051c02b800913c6030c24e84af097e20943ce89b502b208342d3810d051b49ec4e44159936a030c25784bf10463ec418c824b073e27ac105830f0e4a1d7c2c981eb05f24a720a3c0570e2a051c7df8147093a00244f184af097e208c413877f08aa015c24e80c313c205649b5839f0b4e04348b686510f9e164c4cf89e913ce25b420b85ec82b3030c4f08057065e1c541898253060606ac4f5833d02b20dd4165867d09a60a34946817d03e50dd621384af0012119c3b68cf91b4a13e41e88f8282b3030c19787150626094c18181ab255205640a2837520ea405c946817d0a9207cc942875886eb0b2c141876d25410cf602b8277865e217a0a3c0570012278c18c8147093a12bc25f882308aa26d419e92c70ca209da19ed2ed041b127425784bf10463ec44f393b513d5051e24e84af097e208c22a89e9136a051c4f0420b895e12fc4118fb11161003e007808c828f19749e840578416015c24e8009028e083451084af097e20b43c0826d933224ec4ed420d893a083413680c3144209142578e43097e164c411882d1f621e049eb897f146a0f7422f8a2e84db288425784bf105a1e0426f420d918e127410684af0dbe0c1c4e3420d968a51b419e41478416015c24e8009028e083425784bf105a1e044cc82d9047225fa106cae928da0834184869f0671051e24e8375095e12fc411882d0f8e3ec43c084bd09be051c082826c89bf26c449a897e897b0dd424e84af097e208c7d884df084a041425e44df86ea127425784bf105a1e044e384bb80de0e921bad46d17720d8c4168781153e24d41ee8b1f084a2f2219ec3a5041b1f8c3ff83631771082e02b849d06ea484c416878110463ec4192854d0d321a3c105833d041a12ec53990bd13aa276496989d6897712742a686991309083602b849d242620b43c088d5067a094c02b820b06ea0c5424e9213105a1e042a6868f064a12ec26f84f70956260419686010419137e26f849d242620b43c0832509ef0ce4185899689771274909882d0f0220847d781f111f2264c25d84dfa5a6265225dc997280a4d1a1bac20b00ae00241ba88d5131d0836106876b092319d41659396889b0c242ae405f80be2ad2209cab514e62c6a105c33d00ae1274004820b0922104c2a692130d3220b43c0844d13aa0f744b5441383ee104c416878114360f744ba449184161c4c19e8057093a484c416878109223efc24e84bb12f2105c47244bb926a0f744d54491801211369668467009e16fc06182848827127490943e5926a0f7458d41f7a59a07da1a7c7131f7d082e02b820b093a484c4168781069e0f921bac49d0825082e02b800906ea082c24e854d0d320c94258865513b1082e24e9213105a1e0419284b1084a195410589ae86eb0c94258844d092212ec3ed87e31f5e1ffc3a183630bae0dd458a44bb864a) (ReplayFast.packedGroup 6 0x12ac16c87dd0fbe1f1c3ce877d025e045c09b83e5022203421f2ca25065e26fc1f2917104d7093c1358a0e826f0c7434b810d144a08f416c87df0f3a04bc08b877d0fb61efc06284ab13520c8c0d2843b04a6202c088925f086212e409b443189561c4c34386b70daa10c432884970e8e45ba21dc1a50646289411e82d90fbe1e7409781170efa1f6c3df89bf07ca12e41c0825b026d0f963438e27141d0f3e84f840d049e0b221d6c303042e0b221c0d0fb034d0a8692f858f092e06cc009877882270f94097400f9406003c5114019834a123c8e99398801f2644255801905422d7c11e85a10612003c1e6811311e629cc3ee87fb08aa10ec51489d30702038450c804f141e076421f89f483b312840ec83cf08fe0eb221fc46306f64ac487083b688772d7c53987db047a0c2451489d30bfe26a21e7c415079d044e5af8112882f1b943738ee28827105426d440d9f8e4f62150c4ab001e0a841f4c25309210a8600c93fb022729cc3ee87c70f7616841f489be8033003c1e680f4801f288c4c880190ed608f42d08309079a003c8b5916f0a32173c2c38a2516be0cdc3f0877f267e1f6c7d78a2913a627d41c0911514321b744d44019944a0f342d0823d0612003c92e83370fc21dfc99f89f50fba1f1c4e984ab043a26fc00c860310aa038436e811280330f34512925d13a60c2411e83370fb61f743e385a10fc21dfc99f89f5043a26fc3ef879d0f7e26a439e80a30b4e0434027927b14321e141bd8019010a0eec8b588d1228508761508a0e801f26445118a25079a08f42d0800f05b21f843bf933f047a1dac8b5916f0a32173c2c38589145227d48a9930b1431003e5118991144a103412983170b4208f416c87e10efe4cfc3ee87bb0972202c4fa81a3038a028c2d3800f13520384301821c801f08f416c87df0f3a16843ee87bb038a028c2d3810d025e045c461877d0fc21dfc3ed87bf06120c8c09b86870d7e1b5c50c8557001d10364df823d05b21f742d087c70f760fa60b8897684ab0b547a34113a702494c2e7931f041d00662d3811102260954958917301b6006212ac37b0bae05b48548255019e0eec9878908809b0c7425590fd00990f9608b813687a30bf412b8502867f0c245128977143208e419f4197829e299a095c00d07be397204cc5470eba065c09586bd01310e0619293e686ff06b495f4375865e4f021aac32f202e41d423e875883b3105495740f58eb6480c07a85f703b105b62fb816d03c2099c2cd4341847e08dc528433b835641aa105ce83041615e2194c42708750c9e10e837f077614f42c642dfa3a6123a16dc75f22350ae60938e0c852f2cb47fa88550eb61b9c14b86ad0ba24e1470a4141a0720502151c6ad034d0a7e2b785bb0c7d09e60a5887884df3f141374277848a3f4a131c4ab06c2044406484b901860c6c1ac821d0e9a17f410785d924ae07341118096843b103420583cb06fe07ca07ad16f09721a3407a420d89420d4c2c9855f087d082e18d85c50a261cd20fec2d704520b520fbcedd1dc20f6c6c541d59e5a36641ed8f3c828b0dec42041058f520bf4489405d86321a8202bc09f028a07dc082805700122804257936b03aa27344ef81fd0186281c349820b08e211244c5881506120172105c32109a21b7a0fec5a7021a04bc50389ff0f361a4c4088fc083ef041402b8009140212bc4ef84c303f905160a28105013e015c0048127063a12ac0fb875b1402075471284371c3107de02b8105001228044dc89df09860e944e68a070fb609443e582a283ab04744e641bf893e4f5a082c105013e1c5402b8009037e12ac0cb8a0113be21cc50284af117208f411b81d4832f1d742a384cb09ba065a0dfc105013e1c5402b8009037e28044ef8a0910d228141498823105a3ec43c0816306ae07564c58fbf134506fe0828277013d04164398104826f0cbc3ac9231059104160048057028a06fc5008293105a1e0450289b913be0e9416c8137047a04144c541bf90ba027a0a2c00900ae051450489b910c227fa0a2cba516ca2cc433d8b9c81331adc0a280990e5d065e2f5827280871d7c02140b989620ca434c80b908e2482204fc09f032e015c4ef8a0510e60a4c416878107ba25c20cbc00900ae28020a3c60d1475027e439809e8237154c31783e88173214c08e82b8813f015c505811b00ae02e404f92d3028e15343478a06828f046c04f80b900ae00242ae830903ee2b5a04fc0b900ae00240a387eb013e15720a3c14705261534416868f0f024ee459b414785be2cc208dc057141602e419284b100ae195450440b980ae277a053c3070fc902960f9813a813b04744e4404384a60cbc3568e87059647ec2328042813708b40df405f829e4a8a02bc00900ae029404d80a700be027424e87e30ffe0a4c28f8a1a813b002402b80a50136029c02f849d023612bc14988231f6202749b5875b01722cb426a8f80813b12742648417088e13bc907809c8237046c38d875b165a051a08dca1f0ace046c0cb920f13a1065e41c84128237123c1ab8ae481730e942f7405f8ebe127494e84192476135418f80b90fba1f8c7d887ff0526017c4c78597143d02e624e811b0526208c7d8809d0ace02e208dc11b0616159c19d8ac7045e2bfa04ec997091e02720a3c839074a046c9b58abf091e2bda08dcae7091e))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc19d8f9b0402226c25680cf011e0c9a04cc2f9035a09d201dc0a7013200e416a8261001e06d406184ab009e45ac8b793330075026600780c30b4e02643b588770b7e092c4864099801e030c2d3810d014e00e416a875d011227945018a2513a625dc5078a2305b2155c3ee87df0ff611543ce877d0232034409786d713ea22cc475814501a500e600780a7069e00e2044c089013100e600780a7007219d418d825305960a3c3e781d70186013c96689e5140607dc044c341164208cc550408189423bac76e82d907aa10cc2404039807202040444099960a2ddc11a8a6e8113029c130800f036a030c2d38877009e0a1c882803b9e5a3664730803b0f461e9c7f581d50161020600780390ed6092c2df80c30b4e243443b4039814e003c18d84ab009e0224007832f04a6030c2d386c906364aa406481ab0222007c08981d10b8a12ac04c8261036a020425c80df04c6119c10580631ba636847b48e8b012a00e42878155208a02a2089c4ab0f9e083c14386bd02fa01a2053c0a7001e030c2d381a9048a1a5402885a302c9029e4f289bf014e49640078113038a003c2558847023628a20e2c1c5014e003c92c8113849616fc06185a70f9e07a40868112838b0c1c0539259001e030c2d3810d144628944d489d3046e0944206865d141d029e053800f0fd6029c007824b0b7e030c2d3839f10ee07a40288e68822719440a6830704de0ce2053c9e50226029c08dc325001e030c25585a71446280c4df89a9021a0c1c1d287f30fba12b425987fb08aa2864507804f023227d4231837b09820edc9e988bc822727940538a23137e26a4512830727721fcc3ee846f08ee115421a8a0e814f044c4f2800f063628a445f92c7141e288c50189bf1352286432884a1046e0c8c9e880a7101d046610681d88227279400780c3144a169c5148a23137e26a408684b9046e0c1c1918a0f05b219743ed87df081a17ec3df879d05d6093c343811281031dac39486bf112e06da011c5bd03b9003e4c8800f00464b4c4f281cf010226a4235800e8103003c08c81f10e6e0ccc040916b0b56164c011916f0ce219e411781a5062e1c4c24787dd0f76071405185a721d61e5c18181b300363fec1458737270a1b1c3358e168103497449987db1f5e0c245129301045e0694011800f13a628640ff85d70102133c07883e08103003c92e89330fbe1df43ee87bb0fb63ebc11781a503e20c2401183170e264c044e98a1903fe079c2eb824f023645cc18186390a4616ac3a5846d248a3fec47880808233003c08c8a28839f0904011800f1352073c19ac2490bea0d72120c241001e008c8b786790ce20a2c8b5859322de08bc0d28467091e1f743dd81c501463d1c14385a684830cd4007802304821f3c33c8671067e0a2e0a591730516054a120c335067e003c011809927f6094c1208976866b003c01180991451090624787dd0f7608bc0d283090b2618cc3a5862522ba04348b980a30f0a07cc04280db01f508766db93f481ab35dc27540239322003c0118249043a03542b487610d51008e4df821d001e435c2d592d1009a0c7425582410e261064199802302760cd407b82cd08010cd620c8a29066a0b341f240238f2e008a19ac3fd061a4b4432890d70b2608ac19a87dd0f761f1c07b85a7021a10341a583ce843b264410e89be88032c14537822d20910f9620089e4843b09041f2821c882303e49b643e58232003a10eca2513ca0c345af83390fba1f1c10e89d2848327944c8800f04820924278804d05ae1002120c9e507ca003c06a85690ec21aa4007824127f64b4432890d70b2603543d8831d0956104421b899104560c2419a87dd0fbe1eec3e384550f3a013c07c80f72586169c086843106961e1c597443195162a5427a8a7c8823003c12092d10ca24fec86b862701e2035435885690f62013c02680f90822290499d936c882308ac18483350fba1f7c3e3879d01f203dc2d3810d025e045c1628e97077619a4597912b14f90f9616b804d07ca2644200c9770f2a26fa1f2c00f099e08ac42e93fb01ee169c4c88309066a1f743e3810d0ca225dc89c89be879f297c1288a66875b3b942298e3c85431e1c2ac841522761e7a135c1290d2d08262538713063a031434b816d89720f0c10483f0801f27940078a2282c3053c4bb4151862e23cc2984149866e21ec1928b24816f00946df841080ab0c5c25b84a70e260f0c0a4936701b6037c05b801f21fe0fc487d80530b6201540b6826707921d64394941c829312dc2538713078644d433f9367071202dc87d81e10856100209bc4b901c24e22044c7311fce14640a4400f93220c742558713047a02240078697018a4fec53987db0fba3ebc3dd87c71452077409490fb0b2616c450c84b310a6454c978874313a628944d485d701c236fc4bb841102e200940a889be81a34e140974089863a003c34b8089047a0c24255871301a204a606283c301962282068c31d0d2e043492e93850f420cd2044c23d063a1c4c197800f0d2e043404484b7117e242c35f8a2505b21f743ef87c70f3a04a44df80d104d64c341d64129821a4c3409440d1863a03142558713137e0a84135830281130c7434b810d065e08f418480d101121d6c9b586ad258e26a48b590b10b8626fc28686510cda0c8c0b083ce81a30c7434b810d047a) (ReplayFast.packedGroup 6 0x2bbc02f8b228073092c2c980770072264203bc249135101ae7bd82da80730c3c115814f034a0b7c0e0402d807200b4115800f010e00b4007803900d608ac03b824515d629045528a6f15162a9c186808080ef003c01c806b045601da035c039005a08ac007806b010f2d2c5998b2b169a0c2c252815523a901ae01c806b005a08ac0078087048a2bac5778ad915e22b2c1878080810f00e4016800f0456021c97c830702921f747d88a2727f614e450191211775021e0078a2714060c3c2528725110a1e040a489e480d700e4016822b001e06d457585d10ed23d54166806b1d46053c5a58b3316562d3455c8081894a4752035c78f08a635dc6f78f9d1ad604b40c98e2905623b6201cc2490496003c040824b0072114c318863500d60924016822b001e03447aa8e611e7a034c0a793fb15b2029c31583d90aea15bc1b48f2c807303e4035822b005a092c124800f01a202040698087009e36dc88f815f0f1e0bb40e288fd0ece033c01c8990819f003c04088fd019e046c0458d451a920e6c6a040cf877e1b9423180ce8073003c06880d327f62b0c19b87dd0f7642dc2828a0307be00e2043c00f029e03fa027c24926da3a5c3038e611cb63494006804f1caa18cc68f806101d635ec095839080d703e4124824b005a08ac007806b0c6a114c0688081010e0b5a053caef15b215945764087801e15d4053811a80d70924125802d0456021c03582cc814f003c069808b27d203fa035c00f01020ac4176900f1d2e05a403582d6807300e4053406b801e0344069829900d5034e565814f01a501ae36780d127f62b0c19b87e10f6e03fc0a7819d0116046c1de86ff0df239ec7548e0300d63a9a043c249049600b4115800f010e053408980d39596034c5b34113801e03449fd8ac3066e1f747d8800f01fe280c85e8a26810f003c1258249010200b4043833d0ecd03fe9fd80f795de16a457140a7a2ba070c57c4087908a02065528a4114de2a2c3328a50805b03dc0164077831a0202032d36d0be2044a01cc30d029e16945bd8b23091e474c04d402d801e00b401c80650eda0b5c3158a02807300b40078039048a051201cc087007200b4032824d00ee407c2a1928d0022060400b90410d5a0b0c178922a80ef00b412680870072019403b832f0d5a4dec03482c105e207b428b81a680ef003c115802d1406288c043806501f201dc2ce8a2680ef02046cb8d4b1fb2046479b808b1b6a01dc79483db1705021e01c82cd00ff1bf426a4039805a019400780390eda0b5c6cc8f4f1eaa3cf430a83df174d00e60438039048a019407c80f10632029c03f8e97022621f473e850d06c101fe356832f26f601a416082c503da09646da833b0546056c00f807f0cd20eec4fa40a780720914973802d01e203e40438039048a0194115800f039a06349b681c911fa029c0aa8b32814f003c0a683190e2a029c097836100a2059427080ff06061d3479a86150c163d2a097c715058e04bc3a682d9060e0c0c3ee824f0f8e09a40878161173d029e0538b76839b02040e2cf491a96064c7604155969616745a3408781f200b401c82cd048a021c74b84d50dfe0ef44fa940f144610545014087801e00b4043818d02aa1bfc19e8db5077e27d404581aba72635720c6caa51516167455041618b3a2efa0aac4d50599021e07c806500720b343568087001e08ac122808105321b3c0aa8e970562135437986ff1ac6388c7bc8f95011601ae321806a82ab003c1158039048a020403282cd09aa1bfc6b18f9103263b3a01cc02d00ca003c57580390eda0b5c7aa4039805a00e4007814595d60a5a0a0c161132104be5d58fee82372e545688b0d170619945b04119a70a049c70a40cf85560b1201cc24d005b0194115800f04960924067802d0c6a114c08c803901a23984315814f15b10466016863500ca15bc0a08c64805b033c124824b0c0e0194115800f0be218dc3af8039022610446db87b302be00b41b98f511e7620bc2118f2a82273a5c481840a809f013c00640d3960a2dec0d2884a8073290401c8a8a81a32d2c5608b3315f2199459540cf8be2033c94d82d680732a942d28038819f019405440c9932205844df40a9859e17c43af86370dee1bac2b4856f0ea61d4417b82f909161234327859080f30244047801e80cb0194007807905ae091416684d50e2a076c0e685930456020412181d701f20cf2053cbbb0cf62f3203cc00f00ca174431382d725360b32032c00f00ca092c03c85110b9603c41ac4079801e08ac0328245049623ec2c98081048a076c05381831d2e143403c869c814f075c2084081954a29bc5458a510646216a032c00f0ba2418431382490c6218cc88f8065253600f40c08127270a38146fa8e13031a25da032c00f0456164c1248631223e00e420880170a4d013e72d80291ca900e65528a6f14be294455183231f75003e00783f7007100ee03282be8073003c01c803b0352091406184ab0eae45ba01dc00f00720914053831b0186169c22f804f09da09dc93e82830b2601743b589e5140628a44bb8a0f14461c4411f83dd191a3b746c584170fc20f6c0408eed0efe1ce430e4039814e00ec33a916f00761d6c00780a7259a022433a8039018612ac2d3804f0f9e04342c989e51352280c51489d312ee288c16c816b054217743ed89f51f5e)) (q (ReplayFast.packedGroup 6 0xfe47e8e31031500ce12483170b7a4d2c33c86710206101401986390a8600fa089c24503520c4c8d540ff80920fc2054c4af1042208c4088fb11f82006600c8a1480871c5425c840e803328440b1898c80130064004804300a9029e18a8696813b1c0c382857508c9010e053804300ae05541498823105a11543c08935013a17049318973021a044c71b409d814e0594021c05713d6127c149882308aa010c4f085c1093e109c931810d25e638da021c987093e0a4c4118fb106221c942c993770ca2115402b84af13c2109c3f489e9062a12a402181c305963e2c08692f313e5010e25484270882010c3af8127013a315c27c80c50151029e02b80a70882058200cc00900aa006407f811d02aa0a4c4168781126a25e449a835712f9047602b844124c62dbc086829313d627840ad8823104a11543ce832913d20a3433e84d300fa427a07fc1a70033002402a801902aa05041498823105a3ec43c08b0913ce261c0b189ea803312ac0dc80ff0cea05442c98317001201540a0811d04a60b2c147814d02b600644c689990936156c4c9415b93ce27840ad89ec823b015404f85e9028212bc08e81c303821e847d441c3939202e44f6411d823a02740e0c9d5130a1b144ed41b980aa002422080ff0ed605041268dce81ff002402a824d26d6050418b81b904a60cbc405805701fe1a5c08680c50956070424d89e1131a0c8c184878507ea02142d8924501f507060628141095612bc45c84bf13c2208c213845508720d441f841b98882049c2338e09095e027408e88b90936273a0d3c3f700ad069644c857a832718ec31e8569008106362f8863c8013002402b41478ebe0f0c41985f10972319490180df080e1a8c3e0814682fb127c41a4161862e4d2c25385bd0d2e0314233811107ea45d41e383c500f2226c46083850ad60ef20a3c0410c6d008e25481dd018a239a004c00900aa008c0b089e3014e287c24f8323028e05b609583f882c3002402a8161004505965598b0882c30b9c0038076804704a44f1814706462874506849b0c82008c50f4147846625d2094c07703ba1c5c46c85b9029500260048a1b00ae0024094814700a9056e24d855a828f051c50f89e3046e0c8c095868a828f278c4518683131e51b43628a208013002409481470e2601da0aac49f093628520a3d31d062a1a5c0ee8077028e171c24980070d5e116203bc31500ed04a60948054828b12d48a241298252286c4f18a1d064605144c78057141a500c1fb8a1e828b0c5424787dd0fc611547d887ff02c6287c25580570d2e0314506810d09360d8c7ff847725e504a60a28129127e08dc1918691145504a63b6831502aa002416e8697095204a44748ca301e213f20aac3150012051c34b414986c619345e14147895204a40ee87151fae23620a2c3150e2612ac13580088283050411b822f132505064f38231130d04be2f2892081ab12dc16d40d389521c4c18e826a810f04a49314055933601540438057133e034c4d8806f0962267c0538667135d034e02b80a7135e010c4ce80a322c2269a021c75f0f32010a043c05700aa021c06980d48257164c0ee40d581aa267c4d589af13620c2c03782fb028e02b2069c8a301a5025e2588364810f015c02a83150d2e0444341871505ba267c4d7812b133a19f440584d30d5a01f404b8086825712a40518129134d035624f80d480ab015c4cf8055062a1a5c08689af135a2694456849f0616046e32c887f0fd22034849405580aa0fdc18b86e1269616f425380c50d2e45d41fa811104f60a1c8b383c7078a03fc44d807911820ccc2b5817d26da25a202ac0550eda267c4d789ad134a45dc185836713621fa4a01899d0f3212bc41c405580ae129c1f1805501a7267c4d889a5039612c41f54055823608ac02a899f134a269c24d80d28237129c18b80c50d2e0b740888055078612e47ff88a10446007c06d8409074e03ea08cc2cb0d5a0d52089c42725e503fe24a934c81df129c2e4815081d7231401240d589362c62069c4af1171034624f849b167d033e347920881530f041fa40a78ec2129c44840a3895e0c84333409b818e170410f86cc810f12a406281dd0d360e0202fc1b9044100e61d68e3d0aa635dc1769292805b27944df800f144e017c01c802d0103031c38a9263095205b201cc039005a04dc1264077895209aa032d263009f12a40944039809e2cac01c8b4d064a003c5a5802d045607742c986491675013e01c8249005a092c1e6800f00ca2b2c4968b0516fa2dec537814f03ba069418686070456164c3138633223e070475287bd0bbe1784440804e80cb003c0328a26809f164c88f8721001a195c330804e80cb00e402fd3fb045616a4507404f883e201440b4039937e25dc4f2800f04962b0c124802d007208740278aef1646053c24787dd0fbe1eec3be809b01463dec02f875f0c5a01945e7832f0eb21a1c7138bbe809f00b41258039043a017c3af86350c5a01944c8890b065e00b4125821d001e2b0c115814f01aa013c03b8323091e16a43ee87df0f761df404d80a31ef60fcc3ac90a50d0e0acc5de93bd0da638e40c98d2a80cb18d43af8249005a0b3c03280ef1065017e974803904960504016824b043a02a47304039801e092c5618249005a08ac2c986270c6616e42d6827324b20cdc3ee87bb0072) (q (ReplayFast.packedGroup 6 0xdd444286ab0f0202e2098c31906c209140d4900309c9044e098811300ae12a4062804f04c212e4021926301ea1aac50f4131810e11040898a2d026220b43c083d2822f126c221842707ad033624f84af060e015c1499263019a199c411882d021a0b8c3e38fb10f0209a439282d9029a164c11581e881d70b944c6408780ae013c05d804f01d61aac25b805704c2044c04380f5895203140ee80431ffe1a5c84d9410810f03ac02b84a90e2a021a075c04f01ea2dbc075805704c212fc4118fb1095203140ee80430b261a5c182872513d5013e027811380ae129c18e80c50d2e015c13080439ffe4f6c02140c182560d1a027c0c1009e028402b8b6d026e015c101812b2325030602787d10d0e028408b89e0809f28c40a38261096e015c254871507861d140ee80cb0226013c9b382d1018211b409187c4828f051c50f417d82fa1b7a08bc117063e13ca0bdc76d0f31059e09b805682c7038438640cf8bea0cd407094668147031c2e4831b04ed01ae11e944e807f00fc00289b500ae031401f84af02c6127c25f88231f62033c00280a3061626cc03589ba82c7033c06e803f000a2712067c03f000a033c4da849f000a0c2c2ae89c6819f00fc00289b5007e001402b80cf0f622712067c03f000a271c01f8005064a033c0acc49b1375033e00280cf138500fe01f830f093e015c25784bf10463ec40958724829312bc25f882d0f0212ec4f6403f80ae00fc05d803f01ba28c40a3c147142900fe02b803f0f6228d402b803f0f6227ac01f80570f620c1c0aa855c828f12bc1b1849b0cba160c9e8403f807e28d44f585e3146100fe02b85bd0f861f3c1a88651007e285c4f081458bc6284a09cc6ff1ca1037606e8056826328542218a1e823717c425c81430ce60dfc31c8571036d045e1d28fb92299026e04d93f68227037c0a240f583c603d2088c2450b4503e612284ec816b015457c400984c20022058c0b5067502be24188a6800702c400180ae81df03bc79981bb1b0503be74684c51e0903ae25789e281b328b450880d9138103962ba818481bb0c7437040d989ae110a035c1bf0e46164c035886c817745840a340b9889e2bfc2478ac681532dc493b8b74812b062c9ac40858be61d7c31d40838ece3d1a02ec2d90fb61f8c7d787ff0886285c13e8a12807f126c22184270f1100ce19682450ee100be38a83311f7a00ca002c02f000a1c54130800906623ef402b803380ba0c4c0d48245018e02ec08981eb11ba06e400f400580ae00bc1898261001206a46eb802f00ae09840048245062606a406381eb0b6a237405d800511461da4254926308f61d5c01981f30e16119406e931d0da203ac381817b03a5001602b802f0626098400481a91bae0984004802f00ae03bc3b18245062606a406381e5000a07f4019935a805f00bc02b40338176029c06281f301ba059a017c02f04c2002441d8261001200bc042803f0106029c08882dd095200cc24f8a17146602541498a210bea35bc46c80e4812b266418a849f04c200244108823105a20447d8878126ee09b4328832d04a60b2c0ae819b144206bc04a801e810727a44f6875f066217cc041403f814e04340428033005e098400480a9061620ec24f8a17023600fa054c02f04c2002441d89ec810b00cc017849f010902560bb90270016045c09c4085814e043425884bf104a1e7413080090262021405d80c50492025407d4033815200bc1308009006620ec51a4033814e00bc1308033001102a601780b90152126c0aa92d3142502e6053810d062a00bc13080090152126c0aa89e1131a4d2c1848651050e09ec9d885770fbe273c3ce877d065a131a054c02f04c2002405489eb089a265a054c0a7006702ec019809581ba07ca041d0310492064a01fca1726a62662017c057062a020c01782610012029c0aa810d007e28b44f38a110616025405c8a1b0292028c41189d508aa0cb412982cb22da19440cd81af03e605dc813800b022e1a1c054409584c200240ae89d523663fd4517403f8106055401782610012036401f80b9012a208c4168fb10f02058c0ac8986807f0984004815d007e261c4c2830b23663fd44cc403f82c6220c44287ff0f023fd401f83e681b3029c088808302aa00bc130800913d6265c11e830901b202e42398325064228d44ec867d053a134a06cc261001205744ec91b31fea28d205cc13728d9020e0418056812f48bc0114083894e00bc1f486830e2601dca3680d9118e025c05c849b06c61b7c0418309132502e650680b9142d025e463898513b6273c32f8096810720844168faf0f02020a06cc1c313c502561b182931419020e136803f131e214c4c2403f918e29ca017c057034e098400480bb079a036418a82dd018a1a5c0f980dd02ee025407c803f08da15fc7c18d65005e0e847c9403f871a020c233802f9b4a37546b2802f007e0a0c4324083915e020a04ac17701ba059c23693171b4a375476980950afe3e4c29781911cf103660d380d90383119c12a40d984c2002405d83150d2e07cc06e8144817706bc06c80ba837303741e841a784c2002409b876a81cb12d41e180e48337094c114818b800a0a3a07fc86b01fd05961cb8f7682c306a423d4151808e50220a0cd6703364f84787411da85a244207fc053052903060798f6f018203fa081c0471f3d) (ReplayFast.packedGroup 6 0xcc40b7805e848f4c740f04217862a094c197880b0d7e242c03482c30a92085c9464245848e3fda0b2d40f02ca09146ac426f82b242f40aa418f8f261ddc0c7877a832b3c2c3058f0c831306549968189109d09b67728edf00523722092c897085e049210bc21700d10936027824c84d7219ca174269828e01ac0db853b038501be03780b9065602a2131c319279902de2d480b7276a06fa12ac46d1e85072e0e581ae84a316e44648040832b065475c424b853e09e20f2c4a3094a06fa082c313009e2c1c0ab810503c909161ca8d6082cb0e840b2404f848a08ac007824b032202b40dd92e3000a0c2c251804e8497092c122800f04560644056817d0376066c002830b09463b5a127c76d0ed212e408c424185ba008a117c22f07fe0dac443423b90d60a5428d91f6846b3ca479b83db1b2d018e0318f928463049c9a2842d08d108be1ff822f073a0e3c6ad422f9aaa0e5c7b0422983b60642110c68f064a41e2064c0c9047e08ec08941d98442044c11b81d8844308c411e80b882931da40448f1a828b503429240a1814205143ba8148843f1464147421d89ba4dba0fac1f51316167c50441cb83a6072c29d80b4826304c432c80f6841f003c3b640c981b203ac11e80c8841b0224777420b8a2a176a05fc31306060bd43f880bf0401059e05c81c302e206dc0b3816b082a0d4c7624209817205ac0e1420385121844309861b1f3106960d2857e84030bc49834087800a0fe2017c02f010d07de1ce81f6800b001493f4089800a0222016c0050059003e002800e83ff00141b941fd800a0e42014c0050051018e002806283ef001421141ed800a4e120f3c00527f5078e0028aea83b7001492e41d9800a2ada0ebc0051351074e0028b22839f00145d441cd800a10820e5c005160107260028b28838b00145ab41c3800a2d3a0dfc005173d06ee0028a0e837300145ac41b7800a2daa0d7c005162d06ae0028a18834f00144fa419b800a280a0cbc00513a5064e00289be832300144f2418b800a28920bec005144505c60028b6682cf00145b0415b800a2de20acc005158105560028b328293001459d4147800a2caa0a2c005169504c60028aee822f00144c84113800a2b2a086c00515c503de0028aec81eb001452f40ef800a2942075c00514810376002897681b3001453740d3800a2a92068c005152903360028a8a8193001455040c1800a2a8a05dc005083502e60028b04816f00145dd40ad800a289a054c00516f9028e0028a28814300145a3409f83524f1c7e9406b800a2dea02ec7170e32009202ac5170af1014e1778db2809f164c758404d800a4e745604043800a03dc560403f835600fc7be839d1ed100fe1d094448057001406440278d4e1c7200cc005032e2b22004c041004a15bc31c400580560064002802701a2002455c855d007d00260028019004e0344021809f018a002402b8593007e00ac00c80052426208c7d881bf138900fe00c8005009d009e021809f018a00640028009014601340298249007e16f43d8802708ce03bc55f405380320014027805302b200ac1848325096200640028473047a2702029c043013e00240518019000a260a027c043138d00ae00289b500330064015830702aa1574021804e8033014c258802b27721f8c3ff83630032010c04f87b1001205140b18a0c80a70024021809f0032058c0218019007e288200cc02b060e010c04f800900aa12c45ad85d705d2014c02a84b100564ee43f187ff06c61f747d88a15141a033400c405380aa12c401593b90fc61ffc1b1830716b6175c021809f018a12a400480a3080a28444c68a0d047a03847ff8a7500ba102c17089cf06fa014a02ac043013e015450b80a101a628d202ac043142e015402180a1146901560158043013e00240518a17145e51b44cc806b06c500ae015830f00aa02b42c9804303ba027a02bc31904ed00ae02b80090086027c015803f02c62dca02bc02b007e010c04f8005004e278a015c02b0086027c4f580d313c500ae4f08043013e00ac2218651104627ac4f382810f9e1eec3e389870b2605c44b6405580aa02840218b7080ab010c04f84a9018a2dfc2d3810d1eca034c7ff835116e2126c1b185830151014e87d80b68057043c08b4009808600244d884b100aa267c25d87e30ffe0d8c4d24009805600240298057017226d4185812b015902e624f832b00ae028406089e080a700ac19584b10012015c02989c5137626d424d855b1382009c05c405380ae031419584b10176014c06983b913d502ee258849b02aa27849d283070fe62842029c32b0962014c1dc89e280a70cac2588043007e0ee40ad402b8012010c4e3804f0086285c24d80090086271c02b80d302922882013c0c50b7a1f0c18e87b10b4e4d2c28680530d021f5c0158027060102e601f8057018a002492593a5158605f2027ca350142285a021c00500ae04dc0278057008602e405d89c28173010c02a80b9138a036419194031375036602189b481730374027c167009d021e1988715095204c2027c04300aa013c19180570012270404389c5093e23fc0408982810f00241048056809f010c00489b48087015c02780bb0226021c02180a1093e1c6c13080cd01d60362021c1130e36015c25480c5010e013c1308137097207740218fff0b26498c84d81bf01ea)))) (q (q (ReplayFast.packedGroup 6 0x29405e810b0e9d01ae03581d281af00640bd40c18ba2078c78b40978e1e3ec4937876e811b053c116803880cf3bcc77b81671a7d01860c782b503dd00d6116803480b7146c2b64035829e0002014c109261d003620181648003391401a80291c7e025c723800d000220f47f2819f01d235e2000c03500c2000472080971c8e00a471f8501001a04b42018ddb1c9614a40fe403580c200a471f812d000239041d58d23006a025c7238501001a36bc02d90cb108638f486d812d012e391c36786ed25ea14ac7274061825a000472083ab1a4600a404b8e470eee34bc1448e3d10ae37cc03080fb026603c2030d15905663a5c196800d01ae08546ed817d0c7a18e437f872b09e61d9a000c0291c7e003404b836f045e018401b8067012e391c1ed808d01ae376c000408d812e391c0cf87e7209a14b40968e2b00da07da033c0e71af10186014809706de08bc2208e3f001a391c0308daf00ce44243dc4061825a110404b8e470a5a039c6bc819f0fce00c682681e0805338f409c812d0762348c1d18e4100c2025c723852d08ce11040fd87f9225e1e2c0a280291a460184096809701ae38ac69780d10182378414c82d3001e034c32c8e4d050e3764018808c805300346d7802901f618541f68e48828b04b41d88d230746390403080971c8e14b422081fb0fea20140068ddb039904b604b8e47025a348c0a2800c825b025c723800d034a05ac71f90bf1c81025e04b8e41025a348c1da800d02b20d2471f412d801a04b472886fb041e3942096c0971c8206041d78e3f0c0e060403080d5039a39244008623209a392c29981f681e304b46ec4097875211b437d8e50812b128c0dd40778dea0472027c91901b900b600780ad0376128c0c8816d012e003c027817302fa078c03b88810f7a07d4123802d01e20b2c0c8816d0612094c115832d062a180404a41f5832206ec0b9817d02da0c2406e87ab031505ce12480970322013c095416d809e045a04ac173012903c60c8804f02fe06ec2518097045603c40be82490257066c08b866503ad03c60bf800f03ea076c1fc4097801e02b40c8822b0376025c0be824901e20c8c251816c81e3128c05c812b010d025e303802d01e212a4062800f009e07747ff90fb044e173404b858b21ba0292123c00511fd08c60be859f022d089e313909a842f0be49d18052811b0e3404641fd871a15820e6c38d039907ee1c6837683ef0e3484441e1871a0dc20d3c559034d06f61ce81a6834b0e6c0d34181872e069a0b5c395034d059e1c981a682b30e3c0d341458742069a000c3950001025e06f8096825f00643a24123896a094207ace9b0289035601a81f680ab150c02a40578186015a05bc04f0d29025e0088096815f01741a6408180ba07ea01ec0d10cf603d200ccff5001e02b4057803d00d645840578005003200f4040817d046e0d5c15d87dd02aa3ec405b40af803200f4355814722c205f4057890b036e198c7d2887f110220343fe808102e2167420981a708c63f8c1cc84ff085603b439d40af807a028600782688033003c00c80d5015a02240c880d5007a01ac00281f1066e1f747d8817d001e00f405780a102b102be007803d08ea010a035c2730169006601e82cd001e00b406e916102fa022401c814d0032072c93c816b1d32060492392b91dd208743048f40807b458401e82cb00d6003c056830b02fa076c19c87dd1f620a9c06e81970376066c11f84a3014e03140de83f90506045c2c9804f03d101de0be82a703c620740df406b8e2a01dc0be803d00d6089c37f827d007a03641658ff511d609341048eae80d7003c035817d02e2167418a803d01b20b2c17b8331049a022410488eb1d723acc379874d047608c40b3403d807a093c04486ab025e0f2425b875905de02bc17b82910dde4d7437882f9049e00f4007931d014e048c012926d0ba2013c771412392160e1c44c81230aa104be127803d051a00f40be824f015e4c74355824d03c219dc9c38707034a07f201ec0af0ebe00f4113812f254902be0578217048e08c635592b10462488a123c0af08c61aac94c8246815f02bc127c28b0ebe08a60079210834b09f4772855901b902be145875f049a02bc0d285fd0bee248498e81e105161d7c0be829524e608a47d681d9052508a60078593049e3a642cc800f049e022406980d101b208a4324429582fa147404482939dc23b9c30a8ee4834b02bc145875f02fa09340449348815f0a2c3af931d096e1aac37d80af0eb2242c17b82ef285a054c45d81a4815f1bec377875f001e4c7435584ff03c214542888517049e09340448d69015e0fbc0f18ee685174c74355803d044e0bdc177828b03c10a36126820c851750b4934412f868a04ba101c00f0ecd06561018611032a184430786151e21007611784030c79005600a801d01250a262a78543045d00fe01f83bf034d0a061ef8f2284fb003c303876901123e8406441fd88c6069a05dc12703da382a000c0bb03fa200c00091e884f716e4020805d27a9022e04581a682cb0ef40b281a684f308d46c883d91b2508be1dd822f034d09de1a981a6821f21fc08787c92271029618a80a4844343a492d418789660882091c4b700fa061c084812284eb02e4139c67b035d07c618583110225006600c81c882ff003c056416f83e208cc0bf927880bf) (q (ReplayFast.packedGroup 6 0x5f4066817f005a000c777823f0321000e016800f059a000c070811100ae05843da913e8007030c05881b5005a003c044812d1b1e11044758eb90412047c001878d209a01b477b837b0712090404581f3020a024c69f4007a4960374023808b000e030c016804f002a066c16a81d504163c1a00ac00701ba011c045804f002a4c3c235802d0242018405082cd1dde08cc0eb4061a63a07b42328e24809f030c23592e7016200b48e88d4d0312050416682d50dd61bdc0ab87f1040e04940904047800e0c64061924b08d64b9c016804701f6013c0908575207e4a4c00e82cd0cde095c11d404f85aa013a023c0070186492c2358333005a011c0cd82d503aa082c2b64047816201e404880c3005a088c23592e7024215d4477903f04ba049c0e88207059a1662003d24b0632030c23592e7066602c4066817f005a003c10180dd000e15d4111804700c2028416680c9039612940b781c480c30244061802d04460c6405881f3040e0bfc07681270db61bc41cc4047805a018494982cd0dfe1bcc05f8487007e0bf404d4007a49603741018319018611ac9738333016203340bf802d001e001c02391d100ea0d8424c80f5019202fc17e86f1007e012c37e80811d7501d6016800f03e609a40c981cb007a022c069404781da030c016804703d2189420582c700ea44b41b04047802a4c3c92580c3008e1364049807508163fcc98886250266433c05741338c0e4cf409940af815e066a099c1ed024e119470f8e211ae6469c70d412f878612d413d412d805a07b415c4121805a092a08fc4a50a1605f208ec46b1565046e02584d90715027616586a70cde4c7404e404f805a013a085cab31ddd042674b8271081503fe72b90410c7d03de0f383230642075c859819681df1da405980c081cf06b407e806881a7098416692fd1a7208cc0e140cd83ce064205ac0d104ee0332040c1bb04ee066a029c1d304ea02d2018c031005a05fc38d805301de03dc04084f3065e064425c8507280a119c16a8ee2810305fc38d802d0be2034c31c81f9010212e4741805301de03dc018831503ba086c17e811d05aa05fc02980ef032200b4073812a81a705fc38d805301de03dc2f884b9005a00c418a80d31016039c2c581b3248a416a069d38124a6174c1e188310952077a040c17f0e36014c07780f7097200b4018832f0e924e0492980d30ca6174c29f83c30952020207bc02d0ebe319494e80d30ca60bdc17786eb03f24d52077c17f01d706440dd867b0325034e016818c80a71d54018805303da119c09382d51c21014e197929d018600b4018875f08ce046c925814301ea0a140cd403182fe4bac01880eb0322014c00c80d3021a06bc3328129037d014e00280530b2617040cd84a527ae0014a004053805a030c243830b062a12dc0f481eb00a60bf40d682670eb20ce42f587dd004a3ec444b8651220a4b6424c836081d7006425b8fa10a0e07c434380eb036e204c0ad40eb80623e840f885350032076c19c87dd1f62034c08690bd026e06fa069c1db03e2500c19c80f70fba3ec485e8129039d00c638d801903fe175497582d104aa3cec22086070be20dec0e68f571e6220042998030813703fc1b64039a80a003c01680010072026c0694043829e010a06ac76727bd034e06680eb01a6199407740c9859a09a40e5823302de3c540e48663037102f631c819502f902ce064817c80db01b41bc40af846a0a0413c40839eda3e0c0de8d6480c700fc729841c80973bc477c81bd1a75006e0078083059611b40978767003615fc031401b895200b40078083059611b412980b3025e035402587671e12006c15786c10d720acc0578335280902be0618487015d006e04182cb095211b418a8483090a116c090811f017a004c00d88ae81ab1d9c7b640b3862a3dd44378a6c8107003c097800f021211b4041404b836e09dc0b8404983e6241400f82dd001e094c18a837b00923e2c9ae87af25fe012c13f8863014a08bc78990e51e4a406c31486071eaa353479680d51e7901261bd81f3120a007c00784b5062a04bc3b3802d017a01e405291bd01f612142448f25122e01242308de70d720aa4044814b090e0862024c02d04a60c5415683030432055c0c480dc8037003c097876704a612d42368f470036424422b401b9f0600b47848387003646f407d8d650112100c0de826b1ed9006e02481511eda43140d28f92802700b425a8013003602cc1e580db01f610241bd80928213003c097831504a60b2c0ae812d0482088409c8133051e4e542148109054a0a244458e97021504ce007812f0596057409c931d0cee20dc8b9815301b604cc0f9890482674c74007812f0596057409c8677106e054c06d9173017a04ca09cc02d001e1da4106413382ba0b2c016831504a604cc1c481f3003e1ebc97f81031d2e100c3f7845124023b8a099c31504a60b2c09682210d6612d4099812101be10f2099c6b305960c5412981f3003e02943d792ff008e1214117807708ad04b635984b506f6488c2318121023e0e6422b80bd01b61214052410b862a094c110828f272a10a408482a51c6208ba084c6b30fde01a409088af017a41aa078c02d001e030c925848703ca0c2c01692d90e4a19442c983830296151410886390ad21d9a073c253065a038419a85f5231205dc1638dbf03e6) (ReplayFast.packedGroup 6 0x4c19690590b01004e0618009000e00b4008801d0afe088c0098048803b001c007817d00a6007411b8190803b001c107802d27bd0046003820f005a02246e74009800e007410781c1003a001c1078011000605f4016800903b2008e16a8eee80131c5401683190186243c04c81eb00ca002200ec003003200440038089024e07b4016812d0dfa381a008c003004600740128511002100960018019024e07b4003800f004a07740f140259c521bf470a4023800e003c02b802f057a04443da401d800e083c01682d501663bba00dc0b30259005600386fd041d0046003802d001e087434d805e801b00b40c486fd0d121612005c007001e4dc2004c007001e23ec8a14007802a00440058007001200b407483190eaa000c92580df001a006c01182fd05f2007437f86f30dce059401f8e9708060b2405e8125026a511c1c382ab2021007601182f905fa00b400480070016005407483190eaa000c006801b01be02c4008803b003a3a5c7378f25045e02946ef813a803b00b400480070016005407483190eaa000c006801b00220072011c02d0012001c005801501d20c643aa8003001a006c9258011016e21ac01f822f0dfe3a5c00ed29301b9006e3aa85750ade1bf431780ab0212039c0f5400d8016492c00a80090eaa000c18c8011005a0a7c090825b0d4e027400680b7265603fc0288263090a193c00e85750dea020a006c007002a037c004800b024213a40c1875500061a9c12d8011005a0be403482c9024a1bdc37c800d0c790056008800b005a0d0a008c17f01d600540058009005a0b2c48d80110036023c011800b00120b2c129829b0162007c012814b106e1a9c2174025801215d400582cb04a60a6c189802d017a16bc07e82c5288e427c94f80248047006c04780071bca39bc076931e80370044005802d00120b2c48d82530536002c004908b012601cc16286b10d4e0842008c00b005a0024165891b0022024c86480730fdd0046004931d00160b2c129829b08c6097c108400b81ba006c00480070062000c165817f156600b40118d850022002c94991a5032244dc095400b9b0a0b2c1298575056e012c03b86e905de002a008cd851d2e009c1178e310022407a013c10104fd008e0038ab3005a006c004803100060b2c0078023004e006c00480070062000c1658ab3005a000401180291a723b8430380dd0b323a5c076826c8053006c00480070062000c165802d156600a4772819901b900a600d8009000e00c400182cb005a2acc007802789c63b8a011c01b0012001c0188003059600b4085401b800e2acc016801b0056000200dc01b000e0024016814d1b6e057c6bb810308a600e400e86ff007d006e06e8007001200b405c8113028e00d40468db7223e35dc22993ef007d001e011802d0012001c0428003005215bc2fa80e11b7e006c0138152805300b4003818480470024003802d01ca033a00dc009005a18ec37780bc800f11ac004817f03220c2c07b8593000e46440bf84a3084a0432003c00902fe064418580f7000e0cd40bb8179065a164c7e693d720aa42f42518651037e04fc020825b024a1f52003c007001215d42a98335059605a40bf8593084a07c4004800f005203dc19c87dd0fc23ec43db93d7009a128c068808b04720682003c00900361bfc003803f01da008a014c0d90226051c0db87270cc6043a011c0090596006c37f8007007e4e841968625066a0ac41598245038e0024165802b006d001e004801b0de61894165833502f20cb4016800f0a3603841228213044a001c2e9401b805a0d6a00ac031000500260c880090062028a004c02d001e1cdc0bf8767001218f431f85d70b260c2c192833916b61f742379186801300240bf830b0316061c0d540098e6e05fc185800f0ece000c1928607005a00546518f0100120cdc3ed8faf0046006c0148ef7070e15f42888f0907f618ea014c15903023bcc1a48d3e80471104016837b039a3bdc400904d03c214cc29b873e802b005439b8003001e1d9c30b817f064a2acca0080f0802b1cdc00787670c2e01ac11980dc8013002401e817e801305fc0f38003001e00b406a800903ba12a4023812280130024016801501b6008c045812b01ea03b469f8d390dfe012a011c6b306f6488c2318575119a22ba00ac6b30aaa0c2c19b87dd1f6200b409580b101860c6400a8001016e07a40d18593012e4f5c82a84a504ca055200ac02d01f6085c9d08103054a07ac457817480130c2c19b87e10f6e1f747d8800f01c20cd42fa8163084a05a4958826f0116010c0ce400783620bcc01680c50d2e002407d8045022a041c0134003800e11ac9738003023a037401680150406013c01180290aea0dec231891f076e36142cc4029800e000c08e80150406013c06e802308d64b9c016802900b60b3437e891f02520e2408d807100c5016e0168ee28053001c23592e70006047406e802d001e433c2718ee11dca16640d28d851db9008e08e804f08d64b9c01690b700524324011811b0116433c69c402988d64b9c016857505ce0dec23193b7076e00a46c2805b0d95013e01681ed024e381c37f8e08808f13a40974015800e11ac9738003023a03740bf802d025a3bbc75c82cd041204a40954007800600b4007876901de02cc651812d1dde032c12082cc8007003c06e80070ed2))) (q (ReplayFast.packedGroup 5 0x88c0d380b48017001406180070012004c006800b001e07cc0528483020a007c1038003120a004408c81388007001c00480890006007400c81268027005c0068009000e05f4016800f015a022400982cb033600442ce84a501ae3c5c043807b015202e42ee81488027001c00480890006004c00e40178012001c016800f0ed2083c00c80890dfe0b2c0f681271c11005600680050626001c016800f03d2080410f87a88027006426a812c801b0014063800b005a029c120822303e5002e0588004801300147d08033000500160c88009000a045c0bf800702fa025447f40098012003c003920f000e002c0068117001205f4016800f015a167c05d81370ba1003600480070451002e003817d047a045a004c0070166001c0078769005a0304003800f0ed20314254802d0002001c787817d001e07747ff8f012136183c78d40018012150c003802d0002002c0068579041e3bbc08880b2801b002c00080090a86001c016800f20ae003477780b30632030c009802f013e005c3a940138016001c01680011dde02cc0718002801b001c82b800b001e21543b4400b8002001c01680891dde158c10740018012150c003801510ae0034005800105961bac3809159000611747d0801a8003002c0068261000e00246948015001e02b42a1802d00aa15e48a18515000248d40594001800e05f4016800f1e3a000478b8ef301f216742cf813106bd002e00680090a86215c0038d29002a003c056817d005a21346f281831d2e022480782cb00b2002c77b8f1d1c1a3c7c02a8579228614dc3218445000213ec78b81fb027a1654290400d802a001c01682d70e02004c00680891e11004e16b8701002a001c01680b31e11003600680090a86001c8da8056801b0b3400481a905ae150c2b9805d0632090a005c0090a86001c01680890af6145403340098012008c009800b005a0034079890f01da0c64010802503d207ac10282cb01cd008e009800d00fe009a00ec007005a083c011400b801a0074003802d001e15fc00583b3041e02cc78b913703c5009e356832f00320b14160825920f90076006801d03ba12a40628007001e144410e85cd0af616241d983f0803b00b400380b3001e078c2e88f170dfa3b9a006c007005a003c0048013003a00342298e3109a60b74077400d8026003406e401d80260024003802d003a022401384d50dfa158a013c007003a0224016800f015a05f43b4802503ba3c5c2ce819a804b01bc0038089001e02b40be802d0b2618140a4819101460fe42ee84a3035d007607180088027004c003820f005a003c056800b016608c478b40138012001c01680c3121e) (q (ReplayFast.packedGroup 1 0x640f68e06800b00040058009000e003c06b80110cfa01f4269400180160014006801301860054435800700120224000817d005a003c3b48f0f1de6) (ReplayFast.packedGroup 0 0xbf80eb000e00b4004801301120004002801d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36527 : (runProg 6 (evenMask 217) (s36527,get4 s36527 0) p36527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1171,(R (R Z5279 u15 15) u79 79),Z1171,Z1171⟩,⟨(R u103 Z2021 103),Z6036,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z7316,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,(R Z5379 u84 84),Z1346,Z1346⟩,⟨(R u45 Z2312 45),Z6428,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2996 u106 106),(R Z7541 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4314,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1497 93),(R Z5527 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3098,(R (R Z7666 u64 64) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5208 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R Z5754 u106 106),Z1799,Z1799⟩,⟨(R Z2680 u84 84),(R Z6951 u104 104),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3339,(R (R Z7799 u44 44) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,(R (R Z5302 u15 15) u79 79),Z1196,Z1196⟩,⟨(R (R Z2055 u8 8) u39 39),Z6120,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2866 u64 64),(R Z7377 u44 44),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4204 u15 15) u79 79),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1382 u28 28),(R (R Z5408 u84 84) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2334 45),Z6488,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3025,Z7559,Z3025,Z3025⟩⟩,⟨⟨Z558,Z4386,Z558,Z558⟩,⟨(R u29 Z1554 29),(R Z5577 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R Z6747 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3180 u64 64),(R Z7688 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1014 u28 28),(R (R Z5225 u15 15) u79 79),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1837,(R Z5799 u106 106),Z1837,Z1837⟩,⟨Z2750,(R Z7016 u44 44),Z2750,Z2750⟩,⟨Z3437,Z7846,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1224 u8 8),(R (R Z5322 u84 84) u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2189,(R Z6208 u44 44),Z2189,Z2189⟩,⟨Z2893,Z7503,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4232 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1408,(R Z5438 u112 112),Z1408,Z1408⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6544 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3045,(R Z7583 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4594 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5637 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6829 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3234 u64 64),(R (R Z7714 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1117,(R (R Z5243 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1871,(R Z5847 u106 106),Z1871,Z1871⟩,⟨Z2776,Z7092,Z2776,Z2776⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z5353 u84 84),Z1307,Z1307⟩,⟨Z2241,Z6364,Z2241,Z2241⟩,⟨Z2964,(R (R Z7521 u28 28) u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4256 u84 84),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1472 29),Z5480,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2508 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3082,(R (R Z7635 u28 28) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z931 u84 84),Z4716,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,(R (R Z5712 u96 96) u112 112),Z1750,Z1750⟩,⟨Z2651,(R Z6863 u44 44),Z2651,Z2651⟩,⟨Z3301,Z7735,Z3301,Z3301⟩⟩,⟨⟨Z1139,(R (R (R (R Z5261 u15 15) u79 79) u96 96) u106 106),Z1139,Z1139⟩,⟨Z1941,Z5984,Z1941,Z1941⟩,⟨Z2805,(R Z7207 u104 104),Z2805,Z2805⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1177,(R (R Z5283 u15 15) u79 79),Z1177,Z1177⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6060 u28 28),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2841,(R Z7336 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z155 12),Z3881,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1350,(R Z5384 u84 84),Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3000,(R (R Z7545 u64 64) u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),(R Z5540 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3103,(R (R Z7672 u44 44) u64 64),Z3103,Z3103⟩⟩,⟨⟨Z990,(R (R Z5212 u15 15) u79 79),Z990,Z990⟩,⟨(R u103 Z1809 103),Z5759,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),(R Z6970 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3357,(R Z7808 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1200,Z1200⟩,⟨Z2107,Z6136,Z2107,Z2107⟩,⟨Z2871,(R Z7391 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4209 u15 15) u79 79) u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1390,(R Z5412 u84 84),Z1390,Z1390⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6504 u28 28) u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3030,(R Z7566 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4528 u96 96) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5593 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),(R Z6799 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3195,(R Z7692 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R Z5808 u112 112),Z1852,Z1852⟩,⟨Z2757,Z7039,Z2757,Z2757⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1237 72),(R (R Z5329 u84 84) u96 96),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2212 u44 44),(R Z6232 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),Z7507,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1412,(R Z5449 u112 112),Z1412,Z1412⟩,⟨(R u49 Z2491 49),Z6560,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3049,(R Z7610 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5644 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6833 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3244,(R Z7718 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z1122,(R (R (R Z5247 u15 15) u79 79) u96 96),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5859,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,(R Z7107 u28 28),Z2780,Z2780⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1328 u28 28),(R (R Z5363 u84 84) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6380,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2970,Z7525,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4274 u84 84),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1476 29),Z5498,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),(R Z6620 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3086,(R Z7639 u28 28),Z3086,Z3086⟩⟩,⟨⟨Z936,(R (R (R Z5194 u15 15) u79 79) u84 84),Z936,Z936⟩,⟨Z1761,(R Z5723 u96 96),Z1761,Z1761⟩,⟨Z2659,Z6876,Z2659,Z2659⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7748 u44 44),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1144,(R (R (R Z5265 u15 15) u79 79) u96 96),Z1144,Z1144⟩,⟨Z1948,Z5993,Z1948,Z1948⟩,⟨Z2817,(R (R Z7240 u28 28) u104 104),Z2817,Z2817⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1183,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1183,Z1183⟩,⟨(R u103 Z2029 103),(R Z6076 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2847,(R (R Z7346 u28 28) u44 44),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z180 72),(R Z3910 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1356,(R Z5388 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2322 109),Z6456,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R Z7549 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R u78 Z491 78),(R Z4352 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1509 29),Z5557,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),(R Z6688 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7678,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z996,(R (R (R Z5217 u15 15) u79 79) u112 112),Z996,Z996⟩,⟨Z1821,(R Z5779 u112 112),Z1821,Z1821⟩,⟨Z2731,(R Z6982 u28 28),Z2731,Z2731⟩,⟨Z3375,(R Z7818 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1205,(R (R Z5310 u15 15) u79 79),Z1205,Z1205⟩,⟨(R Z2133 u106 106),Z6152,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2879,Z7492,Z2879,Z2879⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4216 u15 15) u79 79),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1394,(R Z5417 u84 84),Z1394,Z1394⟩,⟨(R u45 Z2385 45),(R Z6520 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3034,Z7572,Z3034,Z3034⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4538 u96 96),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1594 93),Z5619,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2586 49),(R Z6807 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3207,(R Z7702 u28 28),Z3207,Z3207⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z5813,Z1859,Z1859⟩,⟨Z2768,(R Z7084 u28 28),Z2768,Z2768⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R (R Z5335 u84 84) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z6260,Z2224,Z2224⟩,⟨Z2946,(R Z7511 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4243 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5468 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u49 Z2495 49),(R Z6573 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3054,(R Z7614 u44 44),Z3054,Z3054⟩⟩,⟨⟨Z906,Z4618,Z906,Z906⟩,⟨Z1712,(R Z5661 u96 96),Z1712,Z1712⟩,⟨Z2626,(R Z6840 u104 104),Z2626,Z2626⟩,⟨Z3258,(R Z7724 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z1128,(R (R Z5252 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1928,Z5874,Z1928,Z1928⟩,⟨Z2784,(R (R Z7151 u64 64) u104 104),Z2784,Z2784⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,(R (R Z5370 u84 84) u96 96),Z1335,Z1335⟩,⟨(R u45 Z2298 45),Z6396,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R Z7532 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4280 u84 84),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1485 93),(R Z5502 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),(R Z6636 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3090,(R Z7645 u44 44),Z3090,Z3090⟩⟩,⟨⟨Z959,(R (R (R Z5199 u15 15) u79 79) u84 84),Z959,Z959⟩,⟨(R Z1786 u39 39),(R (R Z5737 u96 96) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2666,Z6918,Z2666,Z2666⟩,⟨Z3318,(R Z7762 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1148,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1148,Z1148⟩,⟨(R Z1972 u104 104),(R Z6004 u44 44),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2821 103),Z7307,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1190,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1190,Z1190⟩,⟨Z2047,Z6092,Z2047,Z2047⟩,⟨Z2856,(R (R Z7352 u28 28) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4195 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R (R Z5401 u84 84) u106 106),Z1360,Z1360⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨Z3018,Z7553,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z516 12),Z4364,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5570 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2553 113),(R Z6708 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7683,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1005,(R (R Z5221 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1828,Z5787,Z1828,Z1828⟩,⟨Z2742,(R (R Z6991 u28 28) u64 64),Z2742,Z2742⟩,⟨Z3390,Z7833,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,(R Z5314 u84 84),Z1212,Z1212⟩,⟨(R Z2158 u44 44),(R Z6192 u28 28),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2889 u104 104),Z7498,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4226 u15 15) u79 79) u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1401,(R Z5432 u96 96),Z1401,Z1401⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6536,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3041,(R Z7577 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4553,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5632 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6818 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3228,(R (R Z7708 u28 28) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z1108,(R (R Z5238 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1866 u104 104),(R Z5842 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2772,(R Z7088 u44 44),Z2772,Z2772⟩,Z3514⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨(R u93 Z1292 93),(R Z5342 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,(R Z6292 u64 64),Z2237,Z2237⟩,⟨Z2958,(R (R Z7515 u28 28) u44 44),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4248 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),(R Z5476 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2503 49),Z6592,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7626 u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z927,(R Z4668 u106 106),Z927,Z927⟩,⟨Z1734,(R (R Z5688 u106 106) u112 112),Z1734,Z1734⟩,⟨Z2647,(R Z6849 u44 44),Z2647,Z2647⟩,⟨Z3263,(R (R Z7731 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z1135,(R (R Z5256 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1936,Z5956,Z1936,Z1936⟩,⟨Z2791,Z7203,Z2791,Z2791⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,(R (R Z5375 u84 84) u106 106),Z1342,Z1342⟩,⟨(R u45 Z2303 45),Z6412,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,Z7537,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4300 u84 84),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1490 93),(R Z5516 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R (R Z6649 u44 44) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3094,(R (R Z7660 u44 44) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z980,(R (R (R Z5204 u15 15) u79 79) u84 84),Z980,Z980⟩,⟨(R Z1791 u39 39),(R (R Z5744 u96 96) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2676 u84 84),Z6947,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3326,(R Z7777 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z1161,(R (R Z5274 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z1976 u104 104),Z6020,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2828,Z7311,Z2828,Z2828⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1172,(R (R (R Z5280 u15 15) u79 79) u112 112),Z1172,Z1172⟩,⟨(R u103 Z2022 103),Z6048,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),(R Z7319 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z139,Z3878,Z139,Z139⟩,⟨Z1347,(R Z5380 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2997 u106 106),(R Z7542 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5535 u96 96) u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3100,(R Z7667 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5209 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R Z5756 u112 112),Z1800,Z1800⟩,⟨Z2681,(R Z6952 u44 44),Z2681,Z2681⟩,⟨Z3351,(R (R (R Z7802 u44 44) u64 64) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1197,Z1197⟩,⟨(R Z2056 u8 8),Z6124,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,(R Z7378 u44 44),Z2867,Z2867⟩⟩,⟨⟨Z247,(R (R Z4206 u15 15) u79 79),Z247,Z247⟩,⟨(R Z1383 u28 28),(R (R Z5409 u84 84) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2335 45),(R Z6492 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3026,(R Z7560 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4470 u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z5579 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3181 u64 64),(R (R Z7689 u28 28) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z5226 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1846,(R Z5800 u106 106),Z1846,Z1846⟩,⟨Z2751,(R Z7017 u44 44),Z2751,Z2751⟩,⟨Z3488,(R Z7847 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1226 u8 8),(R Z5323 u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R Z7504 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R (R Z4233 u15 15) u79 79) u112 112),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1409,Z5441,Z1409,Z1409⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6548,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3046,(R (R Z7587 u28 28) u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4595 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5640,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6830 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3235 u64 64),(R (R Z7715 u28 28) u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1118,(R (R Z5244 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5848 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2777,Z7093,Z2777,Z2777⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3848,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1315,(R Z5354 u84 84),Z1315,Z1315⟩,⟨Z2276,Z6368,Z2276,Z2276⟩,⟨Z2965,Z7522,Z2965,Z2965⟩⟩,⟨⟨(R u103 Z342 103),(R Z4260 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1473 29),(R (R Z5489 u106 106) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2509 113),(R Z6608 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3083,(R (R Z7636 u28 28) u44 44),Z3083,Z3083⟩⟩,⟨⟨(R Z932 u84 84),Z4723,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R (R Z5718 u96 96) u106 106),Z1751,Z1751⟩,⟨Z2652,(R Z6864 u44 44),Z2652,Z2652⟩,⟨(R Z3311 u112 112),(R (R Z7741 u44 44) u104 104),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1140,(R (R (R Z5262 u15 15) u79 79) u96 96),Z1140,Z1140⟩,⟨Z1943,(R Z5988 u28 28),Z1943,Z1943⟩,⟨(R Z2810 u39 39),(R Z7208 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1179,(R (R Z5284 u15 15) u79 79),Z1179,Z1179⟩,⟨(R (R u103 Z2026 103) u104 104),Z6064,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2843,Z7338,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z161 12),Z3883,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1353,(R (R Z5385 u84 84) u112 112),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3002,(R Z7546 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R Z455 u77 77),Z4336,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1504 29),Z5542,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z6681,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3104,Z7673,Z3104,Z3104⟩⟩,⟨⟨Z992,(R (R Z5213 u15 15) u79 79),Z992,Z992⟩,⟨Z1815,Z5760,Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z6971 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3359,(R Z7810 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,(R (R Z5307 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u109 Z2121 109),(R Z6140 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z7489,Z2873,Z2873⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4210 u15 15) u79 79) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1391,(R Z5414 u84 84),Z1391,Z1391⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6508 u28 28) u44 44),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3031,(R Z7567 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4530 u96 96),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6803,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3199,(R Z7694 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,(R Z5809 u112 112),Z1853,Z1853⟩,⟨Z2762,Z7054,Z2762,Z2762⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z1243 72),(R Z5330 u84 84),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨(R u113 Z2934 113),Z7508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4239 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1443,(R (R Z5459 u96 96) u112 112),Z1443,Z1443⟩,⟨(R u49 Z2492 49),Z6564,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3050,(R (R Z7611 u64 64) u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4610,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6834 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3245,(R Z7719 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z1124,(R (R Z5248 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5863 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,(R Z7111 u44 44),Z2781,Z2781⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1330 u28 28),(R (R Z5364 u84 84) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6384,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2972,Z7527,Z2972,Z2972⟩⟩,⟨⟨(R u72 Z382 72),(R Z4275 u84 84),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1477 29),(R Z5499 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R Z6624 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3087,(R Z7640 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z941,(R (R (R Z5196 u15 15) u79 79) u84 84),Z941,Z941⟩,⟨(R Z1762 u106 106),(R (R (R Z5733 u96 96) u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R Z6877 u64 64),Z2660,Z2660⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7749 u44 44),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1145,(R (R (R Z5266 u15 15) u79 79) u96 96),Z1145,Z1145⟩,⟨Z1950,Z5996,Z1950,Z1950⟩,⟨Z2818,(R (R Z7241 u28 28) u44 44),Z2818,Z2818⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1184,Z1184⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨Z2850,(R Z7347 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4189 u15 15) u79 79) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1357,(R Z5389 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2323 109),Z6460,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R Z7550 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R u78 Z502 78),Z4354,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1531 93),Z5558,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7679,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z999,(R (R Z5218 u15 15) u79 79),Z999,Z999⟩,⟨Z1822,(R Z5780 u112 112),Z1822,Z1822⟩,⟨Z2734,(R (R Z6984 u28 28) u104 104),Z2734,Z2734⟩,⟨Z3382,(R (R Z7822 u44 44) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,(R (R Z5311 u15 15) u79 79),Z1206,Z1206⟩,⟨Z2144,(R Z6168 u64 64),Z2144,Z2144⟩,⟨Z2881,(R Z7493 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z4218 u15 15) u79 79),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1395,(R Z5420 u96 96),Z1395,Z1395⟩,⟨(R u45 Z2394 45),(R Z6524 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3035,Z7573,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4542 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5620 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2587 49),(R Z6811 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3208,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1091,(R (R Z5235 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1860,Z5814,Z1860,Z1860⟩,⟨Z2769,Z7085,Z2769,Z2769⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R Z5337 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2225,(R Z6264 u104 104),Z2225,Z2225⟩,⟨Z2947,(R Z7512 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4244 u15 15) u79 79),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5469,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7617 u44 44) u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z907,(R Z4650 u106 106),Z907,Z907⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨Z2628,(R Z6841 u44 44),Z2628,Z2628⟩,⟨Z3259,(R Z7725 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z1132,(R (R (R Z5253 u15 15) u79 79) u112 112),Z1132,Z1132⟩,⟨Z1930,(R Z5922 u104 104),Z1930,Z1930⟩,⟨Z2785,(R Z7152 u44 44),Z2785,Z2785⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,(R (R Z5371 u84 84) u96 96),Z1336,Z1336⟩,⟨(R u45 Z2299 45),(R Z6400 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z7533,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4286 u84 84) u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1486 93),Z5503,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R Z6640 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3091,(R Z7651 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z960,(R (R (R (R Z5201 u15 15) u79 79) u84 84) u106 106),Z960,Z960⟩,⟨(R Z1787 u39 39),(R Z5741 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2668,(R Z6925 u44 44),Z2668,Z2668⟩,⟨Z3319,(R (R Z7769 u44 44) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z1154,(R (R Z5271 u15 15) u79 79),Z1154,Z1154⟩,⟨(R Z1973 u104 104),Z6008,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2822,Z7308,Z2822,Z2822⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,(R (R Z5299 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z2051 u39 39),Z6096,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2859,(R Z7355 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4199 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,(R Z5404 u84 84),Z1375,Z1375⟩,⟨(R u45 Z2330 45),Z6476,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3020,Z7554,Z3020,Z3020⟩⟩,⟨⟨(R u12 Z521 12),Z4366,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1535 93),Z5573,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z6712 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3158,(R Z7684 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1008,(R (R Z5222 u15 15) u79 79),Z1008,Z1008⟩,⟨Z1830,Z5788,Z1830,Z1830⟩,⟨Z2743,(R Z6994 u44 44),Z2743,Z2743⟩,⟨Z3432,Z7835,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1214,(R (R Z5316 u84 84) u96 96),Z1214,Z1214⟩,⟨(R Z2159 u44 44),Z6196,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2890 u104 104),(R Z7500 u64 64),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4227 u15 15) u79 79) u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1404,Z5433,Z1404,Z1404⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6540 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3042,(R Z7578 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4554,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5633 u106 106) u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6822 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3229,(R (R Z7709 u28 28) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z1111,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1111,Z1111⟩,⟨(R Z1867 u104 104),(R (R Z5843 u106 106) u112 112),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2773,Z7089,Z2773,Z2773⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R Z5343 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨Z2959,(R Z7516 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4250 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1469 29),Z5477,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),Z6596,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3079,(R Z7629 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z928,(R Z4670 u106 106),Z928,Z928⟩,⟨Z1735,(R Z5693 u112 112),Z1735,Z1735⟩,⟨Z2648,Z6850,Z2648,Z2648⟩,⟨Z3291,(R (R Z7732 u28 28) u64 64),Z3291,Z3291⟩⟩,⟨⟨Z1136,(R (R Z5257 u15 15) u79 79),Z1136,Z1136⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨Z2794,(R Z7204 u28 28),Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R Z5376 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2304 45),Z6416,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2993 u106 106),(R Z7538 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4304 u84 84),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1492 93),(R Z5521 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R (R Z6652 u44 44) u64 64),Z2522,Z2522⟩,⟨Z3095,(R Z7661 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z981,(R (R (R Z5205 u15 15) u79 79) u84 84),Z981,Z981⟩,⟨(R u103 Z1796 103),(R (R Z5745 u96 96) u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2677 u84 84),(R Z6948 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3331,Z7789,Z3331,Z3331⟩⟩,⟨⟨Z1167,(R (R Z5275 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z6024,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),(R Z7312 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1173,(R (R Z5281 u15 15) u79 79),Z1173,Z1173⟩,⟨(R u103 Z2023 103),Z6052,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2835,(R Z7321 u28 28),Z2835,Z2835⟩⟩,⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1348,(R Z5381 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2998 u106 106),(R Z7543 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z5537 u96 96) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R Z6672 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3101,(R Z7668 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5210 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1801,Z5757,Z1801,Z1801⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3352,(R Z7803 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R (R (R Z5304 u15 15) u79 79) u112 112),Z1198,Z1198⟩,⟨Z2083,(R Z6128 u28 28),Z2083,Z2083⟩,⟨Z2868,(R (R Z7382 u44 44) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z257,(R (R Z4207 u15 15) u79 79),Z257,Z257⟩,⟨Z1388,(R (R Z5410 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u45 Z2337 45),(R Z6496 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3028,(R Z7563 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4518 u96 96),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),(R Z5580 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R Z6795 u28 28),Z2574,Z2574⟩,⟨(R Z3182 u64 64),(R (R Z7690 u28 28) u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5805,Z1847,Z1847⟩,⟨Z2754,(R (R Z7021 u44 44) u64 64),Z2754,Z2754⟩,⟨Z3489,(R Z7848 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1230 72),(R Z5327 u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2209,Z6216,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7505 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1410,(R Z5443 u96 96),Z1410,Z1410⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6552,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3047,(R Z7589 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4596 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5642,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3242,(R (R Z7716 u28 28) u44 44),Z3242,Z3242⟩⟩,⟨⟨Z1119,(R (R Z5245 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u109 Z1905 109),(R Z5854 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z7094 u64 64),Z2778,Z2778⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3850,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,(R Z5357 u84 84),Z1316,Z1316⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6372 u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2967,(R Z7523 u104 104),Z2967,Z2967⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4272 u84 84) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1474 29),Z5495,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),(R Z6612 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3084,(R Z7637 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R Z933 u84 84),Z4727,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u106 106),(R Z5719 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2653,(R (R Z6868 u44 44) u64 64),Z2653,Z2653⟩,⟨(R Z3312 u96 96),(R Z7742 u104 104),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1142,(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),Z1142,Z1142⟩,⟨Z1945,Z5989,Z1945,Z1945⟩,⟨Z2815,(R Z7231 u44 44),Z2815,Z2815⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1180,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1180,Z1180⟩,⟨(R (R u103 Z2027 103) u104 104),Z6068,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2844,(R Z7342 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z164 u8 8),Z3885,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1354,(R Z5386 u84 84),Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6449 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3003,(R Z7547 u44 44),Z3003,Z3003⟩⟩,⟨⟨Z459,(R Z4344 u106 106),Z459,Z459⟩,⟨(R u29 Z1505 29),(R Z5546 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z6683,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3105,Z7674,Z3105,Z3105⟩⟩,⟨⟨Z993,(R (R (R Z5215 u15 15) u79 79) u106 106),Z993,Z993⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z6975 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3372,(R (R Z7811 u64 64) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1202,(R (R Z5308 u15 15) u79 79),Z1202,Z1202⟩,⟨(R u109 Z2122 109),(R Z6144 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2875,(R Z7490 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4211 u15 15) u79 79) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1392,(R Z5415 u84 84),Z1392,Z1392⟩,⟨Z2382,(R Z6512 u28 28),Z2382,Z2382⟩,⟨Z3032,(R Z7570 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4533 u96 96) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1590 93),(R Z5606 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z6805 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3205,(R (R Z7696 u28 28) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5232 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5811,Z1854,Z1854⟩,⟨Z2763,Z7082,Z2763,Z2763⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5331 u84 84),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2220,Z6248,Z2220,Z2220⟩,⟨(R u113 Z2939 113),Z7509,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4240 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5463 u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2493 49),(R Z6568 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3051,(R Z7612 u44 44),Z3051,Z3051⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3246,(R Z7720 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z1125,(R (R Z5249 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1924,(R Z5864 u112 112),Z1924,Z1924⟩,⟨Z2782,Z7116,Z2782,Z2782⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3856,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1331 u28 28),(R (R (R Z5366 u84 84) u96 96) u106 106),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6388,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2973,Z7528,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4276 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1483 29),(R Z5500 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2514 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3088,(R Z7641 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z957,(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96),Z957,Z957⟩,⟨(R Z1763 u106 106),(R (R Z5735 u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z6880 u64 64),Z2662,Z2662⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7753 u44 44) u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1146,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1146,Z1146⟩,⟨Z1969,(R Z6000 u104 104),Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z7285,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1186,Z1186⟩,⟨Z2042,Z6084,Z2042,Z2042⟩,⟨Z2852,(R Z7348 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R (R (R Z5398 u84 84) u106 106) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2325 109),(R Z6464 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3012,(R (R Z7551 u44 44) u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4356,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5566 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7680,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1001,(R (R Z5219 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1824,(R Z5781 u112 112),Z1824,Z1824⟩,⟨Z2736,(R (R Z6985 u28 28) u44 44),Z2736,Z2736⟩,⟨Z3384,(R Z7824 u44 44),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1208,(R (R Z5312 u15 15) u79 79),Z1208,Z1208⟩,⟨Z2156,Z6180,Z2156,Z2156⟩,⟨Z2884,(R Z7494 u44 44),Z2884,Z2884⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4219 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6532 u28 28) u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3037,Z7574,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4543 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5621,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3209,(R (R Z7706 u28 28) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z1095,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1095,Z1095⟩,⟨Z1864,(R Z5840 u106 106),Z1864,Z1864⟩,⟨Z2770,Z7086,Z2770,Z2770⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R Z5338 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨Z2952,(R Z7513 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4246 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R Z5474 u106 106),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2498 49),Z6584,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7622 u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z908,(R Z4660 u106 106),Z908,Z908⟩,⟨Z1729,Z5671,Z1729,Z1729⟩,⟨Z2645,Z6842,Z2645,Z2645⟩,⟨Z3260,(R (R Z7726 u28 28) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z1133,(R (R Z5254 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1931,Z5938,Z1931,Z1931⟩,⟨Z2786,(R (R Z7157 u44 44) u64 64),Z2786,Z2786⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1337,(R (R Z5372 u84 84) u96 96),Z1337,Z1337⟩,⟨(R u45 Z2301 45),Z6404,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,Z7535,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4288 u84 84) u106 106),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1488 93),Z5511,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),(R Z6644 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3092,(R Z7652 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z962,(R (R (R Z5202 u15 15) u79 79) u84 84),Z962,Z962⟩,⟨(R Z1788 u39 39),(R Z5742 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2671,(R Z6931 u64 64),Z2671,Z2671⟩,⟨Z3320,(R Z7770 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z1155,(R (R (R Z5272 u15 15) u79 79) u112 112),Z1155,Z1155⟩,⟨(R Z1974 u104 104),Z6012,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2823 103),(R Z7309 u28 28),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R (R Z5300 u15 15) u79 79),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6100 u64 64),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2864 u64 64),(R Z7361 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4200 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R Z5406 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2331 45),Z6480,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3021,Z7555,Z3021,Z3021⟩⟩,⟨⟨(R u12 Z522 12),Z4374,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5575,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2555 113),(R Z6730 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3176,(R Z7686 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z5223 u15 15) u79 79),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1831,(R Z5796 u106 106),Z1831,Z1831⟩,⟨Z2748,(R (R Z7009 u44 44) u104 104),Z2748,Z2748⟩,⟨Z3434,(R Z7836 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1216,(R Z5317 u84 84),Z1216,Z1216⟩,⟨(R Z2160 u44 44),Z6200,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2891 u104 104),(R Z7501 u28 28),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1406,Z5434,Z1406,Z1406⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6541 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3043,(R (R Z7581 u28 28) u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5635 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7711 u28 28) u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1114,(R (R Z5241 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1869 u104 104),(R (R Z5844 u106 106) u112 112),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2774,Z7090,Z2774,Z2774⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),(R (R Z5345 u84 84) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,Z6356,Z2239,Z2239⟩,⟨Z2962,(R Z7517 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4251 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1470 29),Z5478,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R Z6600 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3080,(R Z7633 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z929,(R Z4674 u112 112),Z929,Z929⟩,⟨Z1736,(R Z5699 u112 112),Z1736,Z1736⟩,⟨Z2649,(R (R Z6856 u44 44) u104 104),Z2649,Z2649⟩,⟨Z3292,(R Z7733 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z1137,(R (R (R Z5258 u15 15) u79 79) u96 96),Z1137,Z1137⟩,⟨Z1938,Z5976,Z1938,Z1938⟩,⟨Z2796,Z7205,Z2796,Z2796⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R (R Z5377 u84 84) u112 112),Z1344,Z1344⟩,⟨(R u45 Z2305 45),(R Z6420 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2994,(R (R Z7539 u44 44) u104 104),Z2994,Z2994⟩⟩,⟨⟨Z406,(R Z4308 u84 84),Z406,Z406⟩,⟨(R u93 Z1493 93),Z5522,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),Z6656,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3096,(R Z7662 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z982,(R (R (R Z5206 u15 15) u79 79) u84 84),Z982,Z982⟩,⟨(R u103 Z1797 103),(R (R Z5746 u96 96) u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u84 84),Z6949,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3333,(R (R Z7797 u44 44) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1169,(R (R Z5276 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2016 103),(R Z6028 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2830 103),(R Z7313 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1175,(R (R Z5282 u15 15) u79 79),Z1175,Z1175⟩,⟨(R (R u103 Z2024 103) u104 104),Z6056,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2840,(R Z7332 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z149 12),Z3880,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1349,(R (R Z5383 u84 84) u106 106),Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z6440,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R Z7544 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),(R Z4326 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),(R Z5539 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3102,(R Z7669 u44 44),Z3102,Z3102⟩⟩,⟨⟨Z988,(R (R (R Z5211 u15 15) u79 79) u96 96),Z988,Z988⟩,⟨(R u103 Z1808 103),Z5758,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),(R Z6958 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3353,(R Z7804 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1199,Z1199⟩,⟨(R u45 Z2084 45),Z6132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2870,Z7390,Z2870,Z2870⟩⟩,⟨⟨Z266,(R (R Z4208 u15 15) u79 79),Z266,Z266⟩,⟨Z1389,(R (R Z5411 u84 84) u112 112),Z1389,Z1389⟩,⟨(R u109 Z2363 109),(R Z6500 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3029,(R Z7565 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4526 u96 96) u106 106),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),(R Z5591 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z6798 u104 104),Z2575,Z2575⟩,⟨Z3183,(R Z7691 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,(R Z5807 u112 112),Z1848,Z1848⟩,⟨Z2756,Z7029,Z2756,Z2756⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,(R Z5328 u84 84),Z1231,Z1231⟩,⟨(R Z2211 u44 44),Z6224,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2928 113),Z7506,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1411,Z5448,Z1411,Z1411⟩,⟨(R u49 Z2490 49),Z6556,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3048,(R (R Z7605 u44 44) u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4598,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5643 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6832 u28 28) u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3243,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3243,Z3243⟩⟩,⟨⟨Z1121,(R (R Z5246 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z5858,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7100 u44 44),Z2779,Z2779⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3852,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,(R (R Z5358 u84 84) u112 112),Z1327,Z1327⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6376 u44 44),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2969,(R Z7524 u44 44),Z2969,Z2969⟩⟩,⟨⟨(R u72 Z380 72),(R Z4273 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1475 29),Z5497,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2511 113),(R Z6616 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3085,(R Z7638 u28 28),Z3085,Z3085⟩⟩,⟨⟨Z934,(R (R (R Z5193 u15 15) u79 79) u84 84),Z934,Z934⟩,⟨(R Z1760 u106 106),(R (R Z5720 u96 96) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2654,(R Z6873 u64 64),Z2654,Z2654⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7747 u64 64) u104 104),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1143,(R (R (R Z5264 u15 15) u79 79) u96 96),Z1143,Z1143⟩,⟨Z1947,Z5992,Z1947,Z1947⟩,⟨(R u103 Z2816 103),(R Z7237 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),Z1181,Z1181⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6072 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2846,(R (R Z7345 u28 28) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z174 72),Z3886,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1355,(R Z5387 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R Z6452 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3005,(R Z7548 u44 44),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z475 12),(R Z4350 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1507 29),Z5555,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7677 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z995,(R (R Z5216 u15 15) u79 79),Z995,Z995⟩,⟨Z1819,(R Z5772 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R Z6981 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3373,(R (R Z7816 u64 64) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,(R (R Z5309 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z6148,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,Z7491,Z2877,Z2877⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R (R Z4212 u15 15) u79 79) u96 96),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1393,(R Z5416 u84 84),Z1393,Z1393⟩,⟨(R u45 Z2383 45),(R Z6516 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3033,(R Z7571 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4534 u96 96) u112 112),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1592 93),(R Z5612 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6806,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3206,(R Z7699 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5812,Z1858,Z1858⟩,⟨Z2764,Z7083,Z2764,Z2764⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R Z5334 u84 84),Z1254,Z1254⟩,⟨Z2223,Z6256,Z2223,Z2223⟩,⟨Z2942,Z7510,Z2942,Z2942⟩⟩,⟨⟨Z300,(R (R Z4242 u15 15) u79 79),Z300,Z300⟩,⟨(R (R Z1461 u84 84) u96 96),Z5464,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u49 Z2494 49),(R Z6572 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3052,(R Z7613 u44 44),Z3052,Z3052⟩⟩,⟨⟨Z894,Z4616,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5658 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3247,(R (R Z7722 u28 28) u64 64),Z3247,Z3247⟩⟩,⟨⟨Z1127,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1127,Z1127⟩,⟨Z1925,(R Z5866 u112 112),Z1925,Z1925⟩,⟨Z2783,(R Z7122 u28 28),Z2783,Z2783⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1333 u28 28),(R (R (R Z5368 u84 84) u96 96) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2297 45),Z6392,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,(R Z7531 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z385 72),(R Z4277 u84 84),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1484 93),(R Z5501 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R Z6632 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3089,(R (R Z7642 u28 28) u64 64),Z3089,Z3089⟩⟩,⟨⟨Z958,(R (R (R Z5198 u15 15) u79 79) u84 84),Z958,Z958⟩,⟨Z1765,(R (R Z5736 u96 96) u106 106),Z1765,Z1765⟩,⟨Z2665,Z6887,Z2665,Z2665⟩,⟨Z3317,Z7761,Z3317,Z3317⟩⟩,⟨⟨Z1147,(R (R Z5268 u15 15) u79 79),Z1147,Z1147⟩,⟨(R Z1971 u104 104),(R Z6001 u44 44),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2820,(R Z7286 u64 64),Z2820,Z2820⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1187,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1187,Z1187⟩,⟨Z2044,Z6088,Z2044,Z2044⟩,⟨Z2853,(R Z7351 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4194 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,(R (R Z5399 u84 84) u106 106),Z1359,Z1359⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6468 u44 44),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3015,Z7552,Z3015,Z3015⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R u93 Z1533 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6700 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7681 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1002,(R (R Z5220 u15 15) u79 79),Z1002,Z1002⟩,⟨Z1825,Z5786,Z1825,Z1825⟩,⟨Z2737,(R Z6987 u28 28),Z2737,Z2737⟩,⟨Z3385,(R Z7825 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,(R Z5313 u84 84),Z1210,Z1210⟩,⟨(R Z2157 u44 44),Z6184,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2887 u104 104),Z7495,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4220 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1400,(R Z5426 u112 112),Z1400,Z1400⟩,⟨(R u109 Z2420 109),Z6533,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3038,Z7576,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4550 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5622,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R Z6817 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3211,(R (R Z7707 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z1107,(R (R Z5237 u15 15) u79 79),Z1107,Z1107⟩,⟨(R Z1865 u104 104),(R Z5841 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2771,(R Z7087 u104 104),Z2771,Z2771⟩,Z3512⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R u93 Z1287 93),(R Z5339 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,(R Z6289 u64 64),Z2236,Z2236⟩,⟨Z2953,(R (R Z7514 u28 28) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4247 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),Z5475,(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2501 49),Z6588,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7625,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z926,(R Z4662 u106 106),Z926,Z926⟩,⟨Z1733,(R Z5675 u112 112),Z1733,Z1733⟩,⟨Z2646,(R Z6848 u104 104),Z2646,Z2646⟩,⟨Z3261,(R Z7727 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z1134,(R (R Z5255 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1935,(R Z5950 u64 64),Z1935,Z1935⟩,⟨Z2787,Z7165,Z2787,Z2787⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,(R Z5373 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2302 45),(R Z6408 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2987,Z7536,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4297 u84 84),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1489 93),Z5515,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R Z6648 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3093,(R Z7659 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z979,(R (R (R (R Z5203 u15 15) u79 79) u84 84) u112 112),Z979,Z979⟩,⟨Z1789,(R (R Z5743 u96 96) u112 112),Z1789,Z1789⟩,⟨Z2675,Z6946,Z2675,Z2675⟩,⟨Z3325,(R Z7776 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z1158,(R (R Z5273 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1975,Z6016,Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z7310,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,(R (R Z5301 u15 15) u79 79),Z1195,Z1195⟩,⟨(R (R Z2054 u8 8) u39 39),Z6116,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2865 u64 64),(R (R Z7370 u44 44) u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4203 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1381 u28 28),(R Z5407 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2332 45),Z6484,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3023,(R Z7556 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z554,(R Z4378 u96 96),Z554,Z554⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R Z6737 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3179 u64 64),(R Z7687 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1013 u28 28),(R (R (R Z5224 u15 15) u79 79) u96 96),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1834,(R (R Z5797 u106 106) u112 112),Z1834,Z1834⟩,⟨Z2749,(R (R Z7015 u64 64) u104 104),Z2749,Z2749⟩,⟨Z3436,Z7844,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1219,(R Z5318 u84 84),Z1219,Z1219⟩,⟨(R Z2162 u44 44),(R Z6204 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2892 u104 104),Z7502,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4231 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1407,Z5437,Z1407,Z1407⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6543 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3044,(R Z7582 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4593 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5636 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6828 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3233 u64 64),(R (R Z7712 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1116,(R (R (R Z5242 u15 15) u79 79) u112 112),Z1116,Z1116⟩,⟨(R Z1870 u104 104),(R (R Z5845 u106 106) u112 112),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2775,Z7091,Z2775,Z2775⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R (R Z5347 u84 84) u112 112),Z1304,Z1304⟩,⟨Z2240,(R Z6360 u28 28),Z2240,Z2240⟩,⟨Z2963,(R Z7519 u28 28),Z2963,Z2963⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4252 u15 15) u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1471 29),Z5479,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2507 113),(R (R Z6601 u44 44) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3081,(R Z7634 u28 28),Z3081,Z3081⟩⟩,⟨⟨(R Z930 u84 84),(R Z4698 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1737,(R Z5701 u112 112),Z1737,Z1737⟩,⟨Z2650,(R Z6857 u104 104),Z2650,Z2650⟩,⟨Z3295,(R Z7734 u44 44),Z3295,Z3295⟩⟩,⟨⟨Z1138,(R (R (R Z5259 u15 15) u79 79) u96 96),Z1138,Z1138⟩,⟨Z1940,Z5980,Z1940,Z1940⟩,⟨Z2802,Z7206,Z2802,Z2802⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z5378 u84 84),Z1345,Z1345⟩,⟨(R u45 Z2306 45),(R Z6424 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2995 u106 106),(R Z7540 u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4310 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5526,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3097,(R Z7663 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5207 u15 15) u79 79) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1798 103),(R Z5752 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u84 84),Z6950,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3335,(R (R Z7798 u44 44) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1170,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1170,Z1170⟩,⟨(R u103 Z2019 103),Z6032,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2831,Z7314,Z2831,Z2831⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36527 ok36527)
