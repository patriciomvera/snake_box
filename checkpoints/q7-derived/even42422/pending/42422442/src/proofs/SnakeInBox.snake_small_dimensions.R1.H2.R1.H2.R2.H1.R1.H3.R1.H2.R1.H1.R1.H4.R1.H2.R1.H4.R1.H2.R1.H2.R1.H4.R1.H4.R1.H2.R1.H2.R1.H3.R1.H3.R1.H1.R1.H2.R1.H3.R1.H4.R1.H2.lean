import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s25293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 876619) (lf 1062934733740933134) (lf 876619) (lf 876619)) (node (lf 15906726091) (lf 8781623046772594769956) (lf 15906726091) (lf 15906726091))) (node (node (lf 1188959098322862084) (lf 3482023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691421747) (lf 105563585773596) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1044949473161969744) (lf 14295916691) (lf 14295916691)) (lf 132507057856721)) (node (node (lf 82814444134824463330082835) (lf 13087522846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 828759097855115276) (lf 778315) (lf 778315)) (lf 16577896665)) (node (node (lf 10671546511) (lf 1080953531370700830) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 8265060175009817395246) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8781388850795878055956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 963886874261880867) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 828752501791981604) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 9002839861568947552294) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 6789041405042750504968) (lf 119311307530389) (lf 119311307530389)) (lf 16577880243)) (node (node (lf 810733704834072708) (lf 14227767363) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516147) (lf 8264952078723155656732) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 8707908114877520871436) (lf 1663131) (lf 1663131)) (lf 1007723)) (node (node (lf 352291) (lf 1008900880973979692) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9298167919530025418806) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 936845489583292438) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3211609) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 1135039060579942512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436432399) (lf 882796796832153638) (lf 5436432399) (lf 5436432399)) (node (lf 9298240007368015970476) (lf 972885283463430212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453707908) (lf 107213926793232) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 8707610875103090622472) (lf 48934106488855) (lf 48934106488855)) (lf 16980549845)) (node (node (lf 963857191810515078) (lf 734173611149213724) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 6715425577628246376478) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 7674584203072756809742) (lf 15101304989) (lf 15101304989)) (lf 135255903944894)) (node (node (lf 8412526040113556504708) (lf 918833285130903604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 747682759421771784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 828759099465728036) (lf 1892455) (lf 1892455)) (lf 3440941))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 954848888546885648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7584096337) (lf 882806692436803640) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 9076861041537218084932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95668115988618) (lf 117653516083216) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 6051171644292049518604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1684411688424226870)) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 8264925065921484406828) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 1107982274886811662) (lf 15101321375) (lf 15101321375)) (lf 3449251)) (node (node (lf 7046897703) (lf 963877534855512118) (lf 7046897703) (lf 7046897703)) (node (lf 15638077637) (lf 882790748511567884) (lf 15638077637) (lf 15638077637)) (node (lf 16040911047) (lf 7674728330355460833316) (lf 16040911047) (lf 16040911047)) (lf 3473719)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1135012670153392192) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 96767426330644) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 9076861023945032040484) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 12148170899) (lf 123155772080156) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1071975468972752984) (lf 1744981) (lf 1744981)) (lf 1085498367919587536)) (node (node (lf 12013723795) (lf 13087653934) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 131955757547606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 8560117989505461846028) (lf 1007699) (lf 1007699)) (lf 16577667257)) (node (node (lf 12953313437) (lf 1134993975838007326) (lf 12953313437) (lf 12953313437)) (node (lf 1564831) (lf 8264961099116549947444) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 828759098391986196) (lf 1876163) (lf 1876163)) (lf 3391763))) (node (node (node (lf 1089541) (lf 3490127) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1080980466318344259) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 891802894427799588) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 9002947947960004640806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322573461) (lf 100067101294636) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415253)) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 8265006121918684200988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 6051207674188580175886) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1107982275423682582) (lf 7315693637) (lf 7315693637)) (lf 3440927))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221931) (lf 11677319184) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449747471) (lf 1044926383417786406) (lf 7449747471) (lf 7449747471)) (node (lf 7584210991) (lf 1098997068146311256) (lf 7584210991) (lf 7584210991))) (node (node (lf 25839664226311) (lf 107214463729680) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 972874285662797832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443416757)) (node (node (lf 7896026205551422750854) (lf 864780749122306076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 7896017198347805163550) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 9076536752677232869390) (lf 16980353229) (lf 16980353229)) (lf 7584096321)) (node (node (lf 56628540203047) (lf 1008905279020367907) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 891797947497889800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 972874287541846052) (lf 7047274535) (lf 7047274535)) (lf 3408175))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 954862082686615568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 1044936279022436408) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211025) (lf 9003056057440805912656) (lf 7584211025) (lf 7584211025))) (node (node (lf 44531361898509) (lf 123158389325840) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015777091735) (lf 112163071557696) (lf 105015777091735) (lf 105015777091735)) (node (lf 189122443157590) (lf 792714907673067532) (lf 189122443157590) (lf 189122443157590)) (lf 16577880247)) (node (node (lf 85837127663780156267462668) (lf 810734798842003486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 7896026213243641315372) (lf 16980091037) (lf 16980091037)) (node (lf 6510321753) (lf 7674728318260832927758) (lf 6510321753) (lf 6510321753)) (lf 3383707)) (node (node (lf 7046733833) (lf 1080963973643788342) (lf 7046733833) (lf 7046733833)) (node (lf 15637979273) (lf 1062934733606715404) (lf 15637979273) (lf 15637979273)) (node (lf 15503777959) (lf 8560181053094384680996) (lf 15503777959) (lf 15503777959)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 963882476215304259) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1071941933398343700) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 972874287676063782) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3277175) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1071986464089030764) (lf 64327403610181) (lf 64327403610181)) (lf 1085497268139327664)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543159) (lf 138554572243056) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 7674737324360576057356) (lf 1810643) (lf 1810643)) (lf 15638143161)) (node (node (lf 12886196380) (lf 864785697394393132) (lf 12886196380) (lf 12886196380)) (node (lf 12953575609) (lf 7822338320538517733428) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 8707836061681529323540) (lf 1892547) (lf 1892547)) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1008923970718318659) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 972867689868099620) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 9076861025044543668262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093893) (lf 548880) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 7969732104954111623176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936101522781798452)) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548443) (lf 9298113862040845713436) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 7674521152677973508110) (lf 8389369941) (lf 8389369941)) (lf 139104597409980)) (node (node (lf 55528894341157) (lf 864786790463569966) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 9298167931624653324364) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 6789149506826970382372) (lf 15638241445) (lf 15638241445)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 13690830864) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322848423588385046542) (lf 108863463579718) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 132507192090799) (lf 1108015262517346412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750411) (lf 105564055535632) (lf 25840603750411) (lf 25840603750411)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 7969822176946659196936) (lf 119311441649815) (lf 119311441649815)) (lf 134705544077493)) (node (node (lf 221195) (lf 963856087936163868) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 7896071241543333707806) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 8560036925811680657422) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 1035927981531652258) (lf 1135006073083625524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13356277897) (lf 1062934733338279944) (lf 13356277897) (lf 13356277897)) (node (lf 7986798663) (lf 1098975077108449316) (lf 7986798663) (lf 7986798663)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3260777) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 1080980466318344208) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948557) (lf 936856485035114564) (lf 16174948557) (lf 16174948557)) (node (lf 7584161873) (lf 9076861061328427384936) (lf 7584161873) (lf 7584161873))) (node (node (lf 10035389073414974177288) (lf 138549404860432) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 792716007184711692) (lf 15101272279) (lf 15101272279)) (lf 16577781943)) (node (node (lf 12684861581) (lf 864777994370547742) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 8265060173910305767468) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 9076734911060837531662) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 3154468875) (lf 918839882200670272) (lf 3154468875) (lf 3154468875)) (node (lf 15638143113) (lf 738675560569667598) (lf 15638143113) (lf 15638143113)) (node (lf 1908967) (lf 9076689887159191650340) (lf 1908967) (lf 1908967)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 1080976068271767619) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 1044920335768289302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1107982276497424422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 792710509358055432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896691)) (node (node (lf 117108525670547) (lf 13691543628) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 7895990175650529263644) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 9002947933666353479692) (lf 1827019) (lf 1827019)) (lf 135255501242552)) (node (node (lf 15033958558) (lf 954857684640227372) (lf 15033958558) (lf 15033958558)) (node (lf 12953559217) (lf 9298167918430513791028) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 7305649325995941199894) (lf 1925283) (lf 1925283)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 1135030262339436640) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 96768164585510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1044936280431722552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918820095354028164) (lf 89620801110032) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 98967723868206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 792724803009429512) (lf 48934106587207) (lf 48934106587207)) (lf 16443662517)) (node (node (lf 10256777044238822162438) (lf 16912449571) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 8264916051025648255006) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 792723703900438542) (lf 8389369885) (lf 8389369885)) (lf 16510730462)) (node (node (lf 810742502000967812) (lf 1135002774548742190) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295867589) (lf 698136016694919176) (lf 14295867589) (lf 14295867589)) (node (lf 16443547845) (lf 8560036937906308562980) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 16107044880) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 129754184507500) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 7969885260326791331908) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 112155286855696) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 138550545711156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 8707908112678497615880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1684411689229664342)) (node (node (lf 1269899) (lf 1080971123422527516) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 8265060166213724373022) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 891809492772634638) (lf 6376054815) (lf 6376054815)) (lf 3285391)) (node (node (lf 3825524773) (lf 918834384642531382) (lf 3825524773) (lf 3825524773)) (node (lf 15638143175) (lf 698136016963354636) (lf 15638143175) (lf 15638143175)) (node (lf 16577798375) (lf 7969822192339821985828) (lf 16577798375) (lf 16577798375)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880044) (lf 94568469331996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 1044943975603830854) (lf 1728595) (lf 1728595)) (lf 132507192107185)) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 7674584201973245181964) (lf 1777877) (lf 1777877)) (lf 16577781975)) (node (node (lf 10551816850382935736334) (lf 963857187447791646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 8264952088618760306734) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 6789077440436839301140) (lf 942181) (lf 942181)) (lf 3244301)) (node (node (lf 15772000427) (lf 963875884313002048) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874094915720) (lf 828747553117241358) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1974505) (lf 8781587017975575740452) (lf 1974505) (lf 1974505)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 1080969474624847936) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8707908128071660404772) (lf 15906726059) (lf 15906726059))) (node (node (lf 9195012228) (lf 3473779) (lf 9195012228) (lf 9195012228)) (node (lf 3691405331) (lf 112160655638556) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 1062963871671484496) (lf 16309215443) (lf 16309215443)) (lf 132507057856689)) (node (node (lf 10134659219) (lf 11544059948) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 1062946278478807052) (lf 1007711) (lf 1007711)) (lf 16577896633)) (node (node (lf 14966579351) (lf 1080950779504255006) (lf 14966579351) (lf 14966579351)) (node (lf 1564855) (lf 8265096203806836424750) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 792724803814735892) (lf 1892581) (lf 1892581)) (lf 3490065))) (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 963886879429279828) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 882795697320525860) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 7305793449980110340134) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 138549069316126) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 7674485120582419595272) (lf 121510599237781) (lf 121510599237781)) (lf 16309182643)) (node (node (lf 954848892909928580) (lf 14228676692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516139) (lf 7896026204447548293148) (lf 516139) (lf 516139)) (node (lf 999920077649821850) (lf 9003056020057410568204) (lf 999920077649821850) (lf 999920077649821850)) (lf 2072701)) (node (node (lf 1351843) (lf 1080958479508570156) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7896125303430559924288) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 972874286602321942) (lf 7315726437) (lf 7315726437)) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 10469212176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747527) (lf 891803996086911014) (lf 7449747527) (lf 7449747527)) (node (lf 9298226494919463764140) (lf 1098986073030033476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 95668450738192) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 9002758780282980319240) (lf 65426915254295) (lf 65426915254295)) (lf 16980549813)) (node (node (lf 963870386419851410) (lf 711654507528044572) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 7969732108252646506510) (lf 14832804045) (lf 14832804045)) (lf 8389533793)) (node (node (lf 1368103) (lf 954862087988478004) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 96767426232328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 882802294994272292) (lf 7449944167) (lf 7449944167)) (lf 3457325))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 1080949679992307728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 891813891691561016) (lf 6510223377) (lf 6510223377)) (node (lf 7584211053) (lf 9076861042636729712710) (lf 7584211053) (lf 7584211053))) (node (node (lf 95668115988614) (lf 117660831105040) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (lf 13798700558169410289718)) (node (node (lf 10478164980977407000588) (lf 774706001822973982) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 7527082324569524437036) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 7674674275065304383502) (lf 1827031) (lf 1827031)) (lf 3482023)) (node (node (lf 7046750217) (lf 1008906383028650038) (lf 7046750217) (lf 7046750217)) (node (lf 14027366537) (lf 936833944040112140) (lf 14027366537) (lf 14027366537)) (node (lf 16040911015) (lf 8781532974780047196196) (lf 16040911015) (lf 16040911015)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 1135012667535679552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710789) (lf 828747553519894548) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 828759099599945766) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 3162487) (lf 5033287691) (lf 5033287691)) (node (lf 16308936883) (lf 131951865233436) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 1098997064589541464) (lf 48933972369477) (lf 48933972369477)) (lf 1085498367919587504)) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 8707691942095406694412) (lf 614427) (lf 614427)) (lf 16443580633)) (node (node (lf 15100797085) (lf 1135014319085289502) (lf 15100797085) (lf 15100797085)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 972874286468104212) (lf 1876131) (lf 1876131)) (lf 3424531))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 1080980471888609364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 936838887815544859) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 8560262118987189125158) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 3178881) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 105564659515436) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 792723703497785352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329300565)) (node (node (lf 954862087519248516) (lf 15033172003) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 6124994650483552600078) (lf 8389402717) (lf 8389402717)) (lf 139104664527069)) (node (node (lf 1351717) (lf 810743594935025710) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8265096220299510841420) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8707800033984021921814) (lf 7852564549) (lf 7852564549)) (lf 3473695))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155303) (lf 12080021520) (lf 105015240155303) (lf 105015240155303)) (node (lf 6375923727) (lf 1062940781927301158) (lf 6375923727) (lf 6375923727)) (node (lf 7449960495) (lf 1108004267401068632) (lf 7449960495) (lf 7449960495))) (node (node (lf 25840603766799) (lf 100066497314832) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 100067638165556) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1044931879700856840) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104664461525)) (node (node (lf 237595) (lf 864776894858919964) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 8264952079822667284510) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 792724803412082702) (lf 14832738461) (lf 14832738461)) (lf 211114554949696)) (node (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 936833943771676680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 1044931881579905060) (lf 7986864231) (lf 7986864231)) (lf 3440943))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 963870381587218448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 1062950677531951160) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194665) (lf 9003074071839315427408) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361898505) (lf 131952334995472) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505339063) (lf 116561118134336) (lf 135802505339063) (lf 135802505339063)) (node (lf 189122443157588) (lf 7231790286609372577804) (lf 189122443157588) (lf 189122443157588)) (lf 2023655)) (node (node (lf 10537312397) (lf 819744752982736926) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 7674737325460087685134) (lf 6510288977) (lf 6510288977)) (lf 3178761)) (node (node (lf 7046897673) (lf 1135007172595253302) (lf 7046897673) (lf 7046897673)) (node (lf 15638143185) (lf 1071941932861472780) (lf 15638143185) (lf 15638143185)) (node (lf 1908841) (lf 8707755005684329529380) (lf 1908841) (lf 1908841)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 1008918473160097859) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 738675561106538518) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 1044931881714122790) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3309943) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1099008061853302892) (lf 48933972254741) (lf 48933972254741)) (lf 1990771)) (node (node (lf 46732801187861) (lf 12886237248) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 7895918118056491204636) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 7969885229540465754124) (lf 1810635) (lf 1810635)) (lf 135256306680024)) (node (node (lf 15033680028) (lf 864785690951942188) (lf 15033680028) (lf 15033680028)) (node (lf 12953575601) (lf 8855355988668131672116) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 9076861015148939018260) (lf 1892515) (lf 1892515)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1080981565829988419) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1044925283906158628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 882806693846089784) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 1597456) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 123156845821996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 8560027915313891016712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724904574675183108148)) (node (node (lf 47832447049751) (lf 16107462768) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 7969669057857863204878) (lf 6241820701) (lf 6241820701)) (lf 139104597278908)) (node (node (lf 88255274414894044026257412) (lf 954858784151855150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868503918561476612) (lf 9298167936022699835476) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443613413) (lf 7305658340891777351716) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 131404458762415) (lf 14227767312) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920488879407054862) (lf 114361021718608) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16175194343) (lf 7305793459875714990136) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080497675) (lf 105557613084688) (lf 2080497675) (lf 2080497675)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 8560117987306438590472) (lf 135804116164759) (lf 135804116164759)) (lf 9298262528114529304756)) (node (node (lf 1286299) (lf 1008892084880957468) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 8265006123018195828766) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 8707610878401625505806) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 1035923583015338118) (lf 864791194952532022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335815) (lf 1071941932593037320) (lf 14564335815) (lf 14564335815)) (node (lf 7986798631) (lf 1107982276363206692) (lf 7986798631) (lf 7986798631)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 1135023662652096528) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1044942876092203076) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 9076870070726705397868) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023080250851340) (lf 138546787147792) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777879) (lf 792723703766220812) (lf 1777879) (lf 1777879)) (lf 16577650871)) (node (node (lf 14832345229) (lf 918823944785068062) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 8265105209906579554348) (lf 4228309039) (lf 4228309039)) (node (lf 15101272273) (lf 8707908115977032499214) (lf 15101272273) (lf 15101272273)) (lf 3358987)) (node (node (lf 90068884478223274941366282) (lf 918841539252813888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874766020804) (lf 747675606019432462) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16175145189) (lf 7969930278730879074340) (lf 16175145189) (lf 16175145189)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 1080976073842098252) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 1062934734277804054) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623227781164) (lf 7969822193439333613606) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 24740152582155) (lf 3219847) (lf 24740152582155) (lf 24740152582155)) (node (lf 93089501971846011145191444) (lf 116558836432926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 6051171642093026263048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662547)) (node (node (lf 99516339626117) (lf 13690830915) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 8264925057125391384604) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 8560262104693537964044) (lf 1826971) (lf 1826971)) (lf 134155989614776)) (node (node (lf 15033958556) (lf 963864884029186092) (lf 15033958556) (lf 15033958556)) (node (lf 12953526449) (lf 8265006136212335362102) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 7674584207470803320854) (lf 1990851) (lf 1990851)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 1135030259721961539) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 96768164323366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 1062950678941237304) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 86865915133968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 100067235512366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 6789149491433807593480) (lf 48934106587159) (lf 48934106587159)) (lf 139104664576213)) (node (node (lf 10256777044239291965446) (lf 16912769148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 7895990176750040891422) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 6789140487533087719438) (lf 15101305045) (lf 15101305045)) (lf 16510730430)) (node (node (lf 1026919682631049378) (lf 1135002771931029550) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369609413) (lf 698139315229851656) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 8707610890496253411364) (lf 16443547813) (lf 16443547813)) (lf 3244331))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 16912449552) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 130853696135278) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 8560181070686570725444) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 112163272884240) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 105565330604086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 9003056017858387312648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1684411689229664310)) (node (node (lf 1286173) (lf 1134996726765027356) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 9298113863140357341214) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 936845489046421518) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 2617548809) (lf 954863182198366262) (lf 2617548809) (lf 2617548809)) (node (lf 14564253833) (lf 738675560435449868) (lf 14564253833) (lf 14564253833)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 131954281685166) (lf 95667980976156) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 1044943973456347206) (lf 5839167571) (lf 5839167571)) (lf 132507192074449)) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 131955086458956) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843417) (lf 792724803277864972) (lf 1843417) (lf 1843417)) (lf 16577781943)) (node (node (lf 10551960965571011592206) (lf 1008895937332641822) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 792723704303091732) (lf 942183) (lf 942183)) (lf 3162383)) (node (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874766020744) (lf 936826793187565582) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1925227) (lf 9002947946860493013028) (lf 1925227) (lf 1925227)) (lf 3522881))))) (node (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 11068316684945203691532) (lf 1080969471201927232) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 738675560972320788) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8781695104366632828964) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 116558702215196) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 1044953871208480856) (lf 14430134419) (lf 14430134419)) (lf 132507057660081)) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 138552693194836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 1098975075497836556) (lf 778267) (lf 778267)) (lf 16577798361)) (node (node (lf 12819095695) (lf 1080971123556745246) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 9298113871936450363438) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 6789149498030877360148) (lf 1925349) (lf 1925349)) (lf 3522833))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 891802890870751259) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 7674737338654227218470) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 95669054717996) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 8559928836122088685576) (lf 119311307415701) (lf 119311307415701)) (lf 1108019665060905138)) (node (node (lf 954862087519248530) (lf 14362632278) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1007679) (lf 8264961085922410414108) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 9076861010750892507148) (lf 1810525) (lf 1810525)) (lf 8389566573)) (node (node (lf 1368227) (lf 1080958476085649452) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 8265060184905422045248) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1062946279149895702) (lf 7852597349) (lf 7852597349)) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3293529) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 10603446288) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436399631) (lf 891803993939427366) (lf 5436399631) (lf 5436399631)) (node (lf 9298240007367613317292) (lf 972886382975057990) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 17043571204107) (lf 95662008287248) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 828759097586679816) (lf 47834326425623) (lf 47834326425623)) (lf 16443547861)) (node (node (lf 963870385950048390) (lf 783715955829489692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 7527082316872943042590) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 8560027918612425900046) (lf 16980353237) (lf 16980353237)) (lf 8389533761)) (node (node (lf 3691372583) (lf 954862082686738484) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 891809494249029668) (lf 7986815079) (lf 7986815079)) (lf 3506477))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 1134992876326060048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965201) (lf 936849887965347896) (lf 7583965201) (lf 7583965201)) (node (lf 7584211049) (lf 8707836094666878156880) (lf 7584211049) (lf 7584211049))) (node (node (lf 783713206178758790) (lf 123156241842192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 8707502790911056789516) (lf 53332287348821) (lf 53332287348821)) (lf 2023667)) (node (node (lf 10478164998020038606868) (lf 783715955963707422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 7822230229749414133804) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 8560117990604973473806) (lf 1826975) (lf 1826975)) (lf 3514795)) (node (node (lf 3825508361) (lf 1008906378532118582) (lf 3825508361) (lf 3825508361)) (node (lf 15638143173) (lf 972854493581082636) (lf 15638143173) (lf 15638143173)) (node (lf 16577781959) (lf 7674737337554715590692) (lf 16577781959) (lf 16577781959)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 1135014321366990912) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 1044920335634071572) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 891809494383247398) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 80396297311661228071944203) (lf 3211639) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282388627) (lf 138548935098396) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 1062977065811017832) (lf 64327135158341) (lf 64327135158341)) (lf 1085498367919390896)) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 131956428636256) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 7674728317161321299980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443580601)) (node (node (lf 15101075615) (lf 783720904101576748) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 9076626827968315326484) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1135023665269669972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 936838892849070116) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 8707908129171172032550) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017453136196747268) (lf 3244417) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916265447573) (lf 112161729380396) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 6789140484234552836104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329169461)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 8265060165114212745244) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 792716007318929422) (lf 6510321693) (lf 6510321693)) (lf 139104664527037)) (node (node (lf 3557138469) (lf 819750800632234030) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 9298113888429124780108) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 9076861016248450646038) (lf 6778560549) (lf 6778560549)) (lf 3490079))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 12214255632) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449665551) (lf 101166882185272) (lf 7449665551) (lf 7449665551)) (node (lf 13503521126143666995246) (lf 1062977067220303976) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2080514063) (lf 100060054863888) (lf 2080514063) (lf 2080514063)) (node (lf 65424767508503) (lf 105565196386356) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1062946278210371592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664461493)) (node (node (lf 253979) (lf 918820090991370268) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 8855247890182446678046) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 6789149494732342476814) (lf 16980353181) (lf 16980353181)) (lf 1729450434148171840)) (node (node (lf 127005875364007) (lf 1008905279020490804) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027382981) (lf 972862740790706184) (lf 14027382981) (lf 14027382981)) (node (lf 7449927751) (lf 1062946280089419812) (lf 7449927751) (lf 7449927751)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783085) (lf 918839882200645648) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192721) (lf 1071957876786708536) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 9076861048134287851600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 131948912074768) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 117660629778496) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 7674512144379207122956) (lf 14564384981) (lf 14564384981)) (lf 2023639)) (node (node (lf 12684861589) (lf 819741998096760862) (lf 12684861589) (lf 12684861589)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 8560226076996030562318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 1400875) (lf 1135007169977540662) (lf 1400875) (lf 1400875)) (node (lf 14564335753) (lf 698139315632504846) (lf 14564335753) (lf 14564335753)) (node (lf 1621357445551800420) (lf 8781541981979301953572) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 1008918479804039244) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 96767426347030) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1062946280223637542) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3342711) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 1108015261108060268) (lf 64327403610133) (lf 64327403610133)) (lf 7986913395)) (node (node (lf 10182981046450943836164) (lf 12885450816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 8264852999531353325596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 7969930265536739541004) (lf 1810587) (lf 1810587)) (lf 135256306679992)) (node (node (lf 123158188507292) (lf 918828892922937388) (lf 123158188507292) (lf 123158188507292)) (node (lf 106115557171377) (lf 8855392017465150701620) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 792723704437309462) (lf 1990891) (lf 1990891)) (lf 3293463))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1135024762163740739) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1062939682415673380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 891813893100847160) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552966797) (lf 85766403489808) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 131952938975276) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 8707601867903835865096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16980549875)) (node (node (lf 10256632915856606773254) (lf 16107044931) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 6641602572536254922782) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 8559964868217642598414) (lf 8389369933) (lf 8389369933)) (lf 139104060407996)) (node (node (lf 99517413499013) (lf 963865983540813870) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512599404548) (lf 8855446079352376918102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933)) (lf 3260711))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221903) (lf 14362001424) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407022094) (lf 118759068229720) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 132507192058031) (lf 8707908139066776682552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3154370575) (lf 107215269134352) (lf 3154370575) (lf 3154370575)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 8707691939896383438856) (lf 122609976533143) (lf 122609976533143)) (lf 2023543)) (node (node (lf 1302683) (lf 1080953531236483100) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 7822338308443889827870) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 9002758783581515202574) (lf 6510338079) (lf 6510338079)) (lf 3219847)) (node (node (lf 1035927981061849222) (lf 864791188510081078) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638077639) (lf 1098963530357309448) (lf 15638077639) (lf 15638077639)) (node (lf 6912794663) (lf 7305739405685070168100) (lf 6912794663) (lf 6912794663)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 105564995961004) (lf 1080981565829988368) (lf 105564995961004) (lf 105564995961004)) (node (lf 16175079633) (lf 1062957274601717828) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 9076897092324469669996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023080250851336) (lf 138551552344080) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418983) (lf 116561923440716) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 6789140486433576091660) (lf 15101272277) (lf 15101272277)) (lf 16577880279)) (node (node (lf 8117414155484147122316) (lf 918821190502998046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 8855446056262632734764) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 9003056021156922195982) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178765)) (node (node (lf 11745468587) (lf 954868685058244672) (lf 11745468587) (lf 11745468587)) (node (lf 972891882010476680) (lf 747682759824424974) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175145189) (lf 8560226089090658467876) (lf 16175145189) (lf 16175145189)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 1135019267223158860) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 747687708499165220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 8560118003799113007142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 6124958618387998687240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 117108525670533) (lf 13691805772) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532897460) (lf 7822230220953321111580) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 8707836057283482812428) (lf 1728715) (lf 1728715)) (lf 1024123)) (node (node (lf 303139) (lf 1008900880973791267) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 8265060179407863906358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 792724803948953622) (lf 1990819) (lf 1990819)) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 1135039058432458864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 828753594659684379) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 1098979475960266808) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828892453707914) (lf 94568939094032) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002839869819446395028) (lf 105564793733166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 7969741112153366380552) (lf 52232775720983) (lf 52232775720983)) (lf 139104664576181)) (node (node (lf 84023517546408279781031942) (lf 16912449603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1400987) (lf 8264925058224903012382) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 7231862345302922264590) (lf 15101305037) (lf 15101305037)) (lf 16510599358)) (node (node (lf 1026915284114751620) (lf 819754092724666420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931077) (lf 698140414741495816) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 8781397866791225835556) (lf 15369543845) (lf 15369543845)) (lf 3375405))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 864776894657298448) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965261) (lf 134152231018612) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 7969930296323065118788) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86871016292486) (lf 116553870237712) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407757334) (lf 112162400469046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 9076861008551869251592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1684411689229533238)) (node (node (lf 33537050976269) (lf 1134992876326379548) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 8855401012569777553438) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 972874286065451022) (lf 15101321431) (lf 15101321431)) (lf 3318163)) (node (node (lf 7046750245) (lf 963870386754863158) (lf 7046750245) (lf 7046750245)) (node (lf 15637995657) (lf 96767426265100) (lf 15637995657) (lf 15637995657)) (node (lf 15638257831) (lf 8707691955289546227748) (lf 15638257831) (lf 15638257831)) (lf 3408183))) (node (node (node (lf 1140924423) (lf 3375473) (lf 1140924423) (lf 1140924423)) (node (lf 131954281685164) (lf 98966515908636) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430150867) (lf 1062958374113345606) (lf 14430150867) (lf 14430150867)) (lf 132507192074417)) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 8707610877302113878028) (lf 778333) (lf 778333)) (lf 16577650871)) (node (node (lf 10551960982613777399830) (lf 1008893184392585246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 7896071250339426730030) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 7305649324896429572116) (lf 843811) (lf 843811)) (lf 3375377)) (node (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874766004360) (lf 936826796073680910) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7449976939) (lf 9076734923155465437220) (lf 7449976939) (lf 7449976939)) (lf 3547567))))) (node (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 11068532865973856059428) (lf 1080971125838446656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 747682760227078164) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 1062968269717995608) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 132506789224625)) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 7674674273965792755724) (lf 680011) (lf 680011)) (lf 16577798329)) (node (node (lf 8191210140077751713934) (lf 1134996726899245086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564847) (lf 9298167915131978907694) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 7969741118750436147220) (lf 1990885) (lf 1990885)) (lf 3358995))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1008922871206674499) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 891802896575283236) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 8707800042780114944038) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 792716006916276232) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 954862087049461892) (lf 14362001475) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 7896071240443822080028) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 6051198666989325418510) (lf 6510321749) (lf 6510321749)) (lf 8389566557)) (node (node (lf 1400995) (lf 1080971124496269356) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1098975076168925206) (lf 7047258181) (lf 7047258181)) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510351) (lf 11543085072) (lf 97318524510351) (lf 97318524510351)) (node (lf 6376005647) (lf 972868789379727398) (lf 6376005647) (lf 6376005647)) (node (lf 1957999) (lf 1044949474571255888) (lf 1957999) (lf 1957999))) (node (node (lf 25839664226315) (lf 107214061027344) (lf 25839664226315) (lf 25839664226315)) (node (lf 31339772796951) (lf 131953073193006) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 936845488643768328) (lf 65426780905495) (lf 65426780905495)) (lf 16443547829)) (node (node (lf 963870386419851398) (lf 783712101566103580) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 7822230222052832739358) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 8781388847497343172622) (lf 14832803997) (lf 14832803997)) (lf 8389402689)) (node (node (lf 30239724199943) (lf 963869282075697204) (lf 30239724199943) (lf 30239724199943)) (node (lf 6912925767) (lf 882790748243132424) (lf 6912925767) (lf 6912925767)) (node (lf 7047274567) (lf 936845490522816548) (lf 7047274567) (lf 7047274567)) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 810734797835190288) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 972878684984377400) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 123151745310736) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091751) (lf 138550679928886) (lf 105015777091751) (lf 105015777091751)) (node (lf 189121973370964) (lf 6051198665889813790732) (lf 189121973370964) (lf 189121973370964)) (lf 16577880279)) (node (node (lf 10478164998020038606860) (lf 783713201077731358) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 8264952087519248678956) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 8707691943194918322190) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 7046897701) (lf 1080963977066709046) (lf 7046897701) (lf 7046897701)) (node (lf 14564237449) (lf 1044920335097200652) (lf 14564237449) (lf 14564237449)) (node (lf 16577781927) (lf 7969885242734605287460) (lf 16577781927) (lf 16577781927)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 954875276826345539) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1062934734143586324) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930661) (lf 936845490657034278) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 1071984265065775208) (lf 46734814781461) (lf 46734814781461)) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 138553498501216) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 7969876222341210996748) (lf 1827037) (lf 1827037)) (lf 16443449529)) (node (node (lf 15101075613) (lf 810742495423397932) (lf 15101075613) (lf 15101075613)) (node (lf 106115691389105) (lf 8855301945472603127860) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 7969876226739257507860) (lf 1990887) (lf 1990887)) (lf 3293461))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1135023662652096579) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 936838890701586468) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 9003056034351061729318) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479093899) (lf 1335312) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 116559775957036) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 7674584199774221926408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724936101522781798484)) (node (node (lf 47830836371475) (lf 15033172035) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 8265096193911231774748) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 6789077437138304417806) (lf 6241820749) (lf 6241820749)) (lf 139104597410012)) (node (node (lf 29140078338053) (lf 819750794189783086) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 792724804888477732) (lf 15906709733) (lf 15906709733)) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 12885426192) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879407054918) (lf 107763951951940) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16175194347) (lf 1099005864239333480) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 107214597963792) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 1098975075229401096) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664330421)) (node (node (lf 221203) (lf 918841536836894748) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 9297969747952281223198) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 7674593210272011567118) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 819750800901554310) (lf 1080962874132160564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15637995717) (lf 1044920334828765192) (lf 15637995717) (lf 15637995717)) (node (lf 7449927719) (lf 1071953479344177188) (lf 7449927719) (lf 7449927719)) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849709) (lf 954875276826345488) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206733) (lf 891820486613844036) (lf 15101206733) (lf 15101206733)) (node (lf 7584194641) (lf 9076861052532334362712) (lf 7584194641) (lf 7584194641))) (node (node (lf 1224988445433233416) (lf 131954482479120) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 7969660049559096819724) (lf 15101272279) (lf 15101272279)) (lf 2023607)) (node (node (lf 14832345237) (lf 864780749256523806) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 8707800029585975410702) (lf 15101321425) (lf 15101321425)) (lf 3260681)) (node (node (lf 3154485291) (lf 918839888039215168) (lf 3154485291) (lf 3154485291)) (node (lf 15638077577) (lf 698140415144149006) (lf 15638077577) (lf 15638077577)) (node (lf 16175145191) (lf 9002902910864219226148) (lf 16175145191) (lf 16175145191)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 1080976071694614604) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 828747553654112278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 1098975077242667046) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1108016360619688046) (lf 64327135043605) (lf 64327135043605)) (lf 111830139851395719213236274)) (node (node (lf 10182981059645083369476) (lf 13087801408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 8264916049926136627228) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 8707800028486463782924) (lf 1827027) (lf 1827027)) (lf 135256306548920)) (node (node (lf 123158188507292) (lf 918841537910636588) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559225) (lf 8855446060660679245876) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 6789140491931134230550) (lf 1925315) (lf 1925315)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 34637770711055) (lf 1080987066810892384) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1071946881670430756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 972878686393663544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774704907278172292) (lf 107212852920336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 138550008840236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 9002749773083725561864) (lf 1761367) (lf 1761367)) (lf 16443662549)) (node (node (lf 10256777031044682629126) (lf 16107724912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165)) (lf 1139544861982818492)) (node (node (lf 125906229502117) (lf 1080959575597277230) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910645915652) (lf 9298240000213807661152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 7969741127546529169444) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 15033171984) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879004368910) (lf 127555161251944) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16175194287) (lf 9076861034940148318264) (lf 16175194287) (lf 16175194287))) (node (node (lf 81604190059559036492267526) (lf 112161125400592) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855654) (lf 131953475846196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (lf 65427854778423)) (node (node (lf 1269907) (lf 1080949679992627228) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 7896125284738862252062) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 828759097989333006) (lf 778327) (lf 778327)) (lf 3227907)) (node (node (lf 8486322024707295297670) (lf 918834390481076278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382921) (lf 1107970729612066824) (lf 14027382921) (lf 14027382921)) (node (lf 16040927463) (lf 7674674287159932289060) (lf 16040927463) (lf 16040927463)) (lf 3473717))) (node (node (node (lf 13355901063) (lf 3162479) (lf 13355901063) (lf 13355901063)) (node (lf 131953275027628) (lf 86871887822876) (lf 131953275027628) (lf 131953275027628)) (node (lf 131956429430988) (lf 1071964473856475204) (lf 131956429430988) (lf 131956429430988)) (lf 132507192107217)) (node (node (lf 1225023080250834952) (lf 10940022812) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968418967) (lf 117661435084876) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 7305649320498383061004) (lf 15101272277) (lf 15101272277)) (lf 16577880247)) (node (node (lf 1302559) (lf 954849988058832926) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 9076861011850404134926) (lf 843877) (lf 843877)) (lf 3195149)) (node (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476048404616) (lf 96767426281486) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1908965) (lf 8707800041680603316260) (lf 1908965) (lf 1908965)) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 1135019269370642508) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114897932) (lf 96768030367780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 8707691956389057855526) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 792711608869699592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880275)) (node (node (lf 117110136348821) (lf 14228414548) (lf 117110136348821) (lf 117110136348821)) (node (lf 499755) (lf 7896017197248293535772) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 9002983962463372509196) (lf 1728667) (lf 1728667)) (lf 1007731)) (node (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8855446061760190873654) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 828759098526203926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693))) (node (node (node (lf 10000343173) (lf 3178841) (lf 10000343173) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 1135039055815114819) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747531) (lf 828753601303609382) (lf 7449747531) (lf 7449747531)) (node (lf 8855504637150434525356) (lf 1107986675215024184) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 94562496643088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 8560036922513145774088) (lf 65426915254343) (lf 65426915254343)) (lf 16980549861)) (node (node (lf 819742003734659206) (lf 16913031292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295240175770) (lf 8855220868584682405918) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 7305649321597894688782) (lf 16980386013) (lf 16980386013)) (lf 15973728446)) (node (node (lf 1026919682161262724) (lf 864790095440904244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369674949) (lf 738675560167014408) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041038983332) (lf 9002758795676143108132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 918820090991050768) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 135251742646390) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 8707800059272789360708) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 116561319460880) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 116560447045686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 5460875833932270125068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13798700558169410289718)) (node (node (lf 51129237020685) (lf 1135014318951071772) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058221) (lf 9298167906335885885470) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1044931880103510030) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 3825524745) (lf 963870381587324982) (lf 3825524745) (lf 3825524745)) (node (lf 14564335813) (lf 828747552983023628) (lf 14564335813) (lf 14564335813)) (node (lf 16577847527) (lf 7305793448880598712356) (lf 16577847527) (lf 16577847527)) (lf 3424567))) (node (node (node (lf 1140924421) (lf 3457393) (lf 1140924421) (lf 1140924421)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1071965573368102982) (lf 16309199059) (lf 16309199059)) (lf 132507191877809)) (node (node (lf 5570207763) (lf 10603749406) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 117661971955796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 9002758782482003574796) (lf 761931) (lf 761931)) (lf 16577896681)) (node (node (lf 10551960982613777399822) (lf 1008913529518686238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581247) (lf 8265006131814288850990) (lf 1581247) (lf 1581247)) (node (lf 876611) (lf 7674584206371291693076) (lf 876611) (lf 876611)) (lf 3408145)) (node (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 1044920335231418382) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 8560262117887677497380) (lf 16040960235) (lf 16040960235)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p25293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b760188f550d631b7404045c19bee37941d086b10b8217742eb85d91b6a37e46fe819f03be17f46eb87110e1a37cc6fd84bf0d2a2192358c0591f1237cc7c38dd70e0e1c347c28dfd1bf636d42e88f59097e1a54392880d1022226c429888511261abc35886df0912124424a829305a637846bf8d9b009a3cc27c4c7111bae3e1e0ef8db51b8e06947b881d29f0701641d084c11f060f227c2c059074206942ee8eeb03aa366c16182ef1bfa0c1c2638f839016203c44c88790ed61e4c0408003027113861e78de1073e00c42704f818bfe18fa7bfc2ef03a93df62ff865c9ef719d42eb865c9ef30b0c0ea4f778f061e9a78cc1fd067d1b861e78de08dbb3c64400457b8dc215ec36e4f758dfe37ec1e78de11ee700c47aa4f719c4a3dbe1268f6d9bf211346a04f638bba3baa7afcdb50bba3b9a7acc3a10ba212fc1e44e25849e3b8a330cf5f1bee01443308caf00da01a40358de51b3638941d083e71be613047b183c88cc337dc02881eb03c6375c6e38db5073601d403c8d9b1bca19847ac85c7074217b4435889910160c1c3848dfc9eb301e46f285c7074201d46cd80511be613047ac83c88cc3197c330827b049e37e27b5c21d04220cfa7afcf5f195e3dac03c81e31b693dae7af8f698bd60fda7b3cea510193d960058017094e0acc0934f5f80d636d40f08dd71ebe371a7b1c66b1eb320447ac85ec9ec314642194f5f873601ac6da819f1bc201b46f280691b3638941cf80511ebe37f416983071022214c3db8873039617b4119865f04f53d7e03685eb0e120fca1dac221017610242188de100620ed27aec00b002a168c7ae4f5b84423d6a7aecdf70b4e08846f08f5b886202ea7acc85310e53d5e1788dfc9eab0e7c2d584e189220eda26fc4df0a2e138223ec47d09b93d4e24983b69ea30c1c7a5cf4b02713d3e1cd81909e9b00bc0158cf89e970b0440743078ba2131c1e44305860a0ccc1834f49801e002c09f4f4780160502160c8790f250af6160832d05793a8e03c8ea290cb160436c8865113622327a2c50f1e870e0c39e4147807a020c00a80ba8287051c00b81429e831bbc774488b8b8a169434a85ed10d6226444586da9e7f068c02381b88c8b040c09046418c8a16143204f3d86561cfa452c8a50f8722043e14f3b88ca117c57d4f3983de090279bc5bd0381023e04780b685d70bac172833e9e6b2a5c549830d15293cce0818140965b028c5964e258b8e17247124f318206049a797ce91067e1a8414841d78bce075a20fc37b083d3cb606f81f7011e08ba3efc8970fbd3cae04780b89e5305640a980b888ff11fc3524f27811e0372792c1a703ee009a791c0190b3d3c8643c88869e3f01340914f1d834a178c2cf4f1b8bc601ac0e94f1991361db278bc80b11321daa76ec0171db920c644b883094eb2ed42318a749e2b0e7c1da4f139132202a788c5150a4210d2787ca55149a04cc5224f0d873e169c1da4f0b84260cfa34dc69b0a451b3e36787329e13040c09140c18aca0e2439f40bd817a00340604f0788d203ca782c543077210d237ec5630dfa1cf2781c14d06ee03540bf4f018bf211c43484eff86fe1b2e372873c8d771b2c35d859e9dfb0dfc2af873d0bbe0d7429f87350bfe3bc277dc55f1df1107e0fa826d04cd106e20d84ff083d3be61bf873e899b133477bc7610f513bd65868b0f0e8a2bba779c5490e693bc639987350d3216cc2cf412584e21a2a054c125001e04aa003c007000610440544eef834601042dd82b1037d1d5600487550ea53bb6302840689af01dc26b4ec58dca1cf428b86a4800300140008ec489af0ea426b85e507953bae0d282ed03a93ba61c1873a8f1f06942f481d28ebb1d743c74ee7834a0752772c16d02413b8e0d285dd03a53b861ad81929dbf06040a08edd803a037276dc1990a82064276cc28f067d3b5e14383009087013409344d189a20f2a3acc7591086139a76ac1a503a53b4e08181449da30e9c0d1804f004d21de44c88769d9f1d744444c039806148a766c68704f53b2e0d281ce9d931d541e58841096e139a763c24b048a0cfa762c4e71d3a0eda761c87910853ace1bd839c8f4b3acc3d24ec188a23afe3b187aa9d7b075c2f185e70e813aee2f381d49d7306940eb4eb7820604fa75aca9703162a02410c8211d6722a442a411d823a04640134eb18a8612b2757c3a9079529de0c6818f14ed3ab61d485e907953aae29e846f08691de644787789d5322a44104ea790f21e32456c88f11593a9644d88009d4717a40ea483b90aa20de4548836904f1e0c42b47638ec6209a3dfc8a10f7d1da63b4882108a91d863b0883a9d430d647474e9f89ce3a76400889b10813a6e3ea88970f393a66400889b10d93a5e0aa815901b93a562ff863c9d2707d4131487f8ec621fa748c1a703520cfa747c1f504591ece1b687b29d1b030c745c7630f0203ca3cdc7f30f0722843cd47658eca1e0a744c7f30fa722843e94e8787560eb42914e8588f61332059c0b3036a08ba741c61304153a06143886383ea0d7c19f47fb829614e40b247b385020b62071c8990f650386070801501c51d9e3b387fa8fa31d9c3e847518ea2218c2c047cd91021f323e3c8a90f8d227e450889e9cff1fc473ec8a90f491eb642f87ac8f431d943d04e7b8296027c0b38e7981e639de3cd88a10efd) (q (ReplayFast.packedGroup 6 0x75e03a81a505fa075a330c24d049e3db21dacdc7195e00c400a8f5d076a198243ac1e11b691dee0d2877a8fc713041e447b580ae1ed40d28db48f6b015c02a8db51b361dee1768ea28ea7179c7bf44d1875217a426844a18942148a36ec89b10e91ace2d584970d6517f644c877a8427159c1c581988423003436e413b91521f8c19440319bea00c4028821100f201dc03680731b6a366c6578d41033e084c38887070e1a37cc6fe8dfb05a6174c26186950dbe224444a88790fde1ed43b78797039604e409d8003019602022e8c39b04f9084e03c8db500da32bc0ef8dd6842300c40288df51bca0844109806900d6366c6da85d50e221c1c3868df31bfa37ec2608f590d2a15f616985fc896b03ec08bc4930072045a109cdf5006208446f28caf042636d42ea87110e0e1c346f98dfd1bf60bd425f82e88493092419f4213995e08446f280751b36084c6f984c10e0e1c346fe8dfb05ea1744174c6951ee9084e388821081a700b407d80d3010108466f283a100a2375c108806900d6019c6cd8db51a820b240cf85d507e237cc26083c91022203c42988790f6e1e4c0e5813b019637dc52642119bae32bc1748dd7195e37941098df300a200640058017002a01d40388d9b1a8212d40738dc719f208440b5857d07e908466f284c11bae35fc07d82111bfa0bd41668f4a842335046f28c2d042211346fc44b59bca37cc2ee8caf07ea12d40168f4d1afe17360b5857d82460ee405c44b5896a37f426080810ee21fbc40985cd1b8d084e6eb821300ea0ba2109cdd7074201446cd87050e1637f46fd85d1098e0b3418386950bf908462ee867d049e09ec13b81d10732084410940d38ed622643c887710fde204c3b6889b0ea60e841e481370afa034c0044ecf8b2a1972446c4c7059a3d422e6c3a1079217346fc824f0dde07422f8c0cb027512d61668ece806337d40188caf07ba12d22e0c39f108912d60188caf1bea37941d084b507e2020c6f9800f0b823d8c4468db500ca17541e4880d113620042f8870d1bf517060188caf1bea12d46f28d9b00c6170225acde51bae3b7c25a8d9a9dbf018c0418f0b07e20fa401f8df31bc235fc2608ede9e170b0c1648f5e90cb069475145f18052010c7aa8de0896b17c41f883e91be637844328db50dc237846f98dd71afe124c7858dfd0dfe37ec15e829715a212c6258851109693c2e2ea83a1097e0b2c4224865874206940ea82c305fa37f42e884bf10ca2116249803909ce2104422889b10a6200444983b70af21b7a771cedf10c937de6fb8a549dbf03ec24988478272139c3cb87ef108d37de37984de911b12dc25f8f570289221e2c2865c90cb35fc370c03f0105138601e808285c700e424980fb076e04e43ff824b91321e42018cdf500621384171824b0e1a37ec2d586e089c3379402c82e30af215dc2708df310ca1c1c7c28dfc90cb375c6f281df1b6a3dc46e344e185c61c2c6fd85ab07ca3782174c1df1b690b8e03e824b0e221c1c3868df31bfa37ec2e08de51b8e21946da82e91b360b8c67c80e71a820e6c76f42e384961c446f9870d1bf601f42e08de509c21c1c6fe8dc710ca36d41748d9b0d2a0b8c6f9839b063a37dc1498d7f092a1aca270c88710f2201427042e98ba6130c169888c85c71c1c6fe87111be61c346fd88651b6a174c61682c3063222342618d9b0bf20ba41718f6b04f921962ed81a51dd638940ea8d9b1bf20b0c26185cb111917063838dfd0e1a37ec34a87111be63d642e88f82849730b46eb81df1b6a371c0d285dd0b823b8c0ea8cf9049621941798f0b1d8d21966eb8dc703be36d42178d4100fa3dc46f288651bfa17740d281d507b237cc1618d9b098615ec44a87ef0f2e033409d488d8d2a1b7c446889b100213827b8cf711dc53c2e7b583990bf209f276fc1811dbe066476d84d50ae937de022816b1e1206440cd853b030615d2444c8010926226c42084ea910b03ec09c46dd830203722e0c0e71b8e3504217c24d1dc5108e21784230a4500c66fa80310aee15e44428dfd1bee375c388870d1e1637cc6fd8db50b56378402b83cf1f0a379217dc6e50b3d0bd602c8f5884270bd417d833e806337d42e085af110a37f46fb8dd70e221c346f98dfb0d2a3c2c6da819f0ba6371c34180311bc23e1c1e78de4806330b41cf80311eaa124433186dd100e1c8c6cd885310ce22242c086b30bf60a4c31e821f04260e6c18e82e305d20cfa7c3c8851bee375c7858db51bfa174c02b870d1bf61a543888df31f0b3d647c1c4bf1eeb204442988930db13c2e3868dfb0e2237cc6fe81a50bba075477582c31b363b3c6f286e10dbb015436e4ecf8ba23e0a6fbc8851bfa077c6da8dc7034a17740ea81d3058609346a080531f0e37941d483cf1bc200c404087710fde22542bd84b7079522162ec87050e0e37cc6eb81df1f0e36d46f281a503aa0bf47ba8d9b100201541e7889b1bc21db4018808090f71fbc44a472d8c7618fc3968f0a8dc717441d08307098e17f640886e310a6224a2e0cdf70b8221946fe85fd1b6a077c6eb87110e1a37cc6fd86950e4a1b84331c03109223d543578ecf100d17f62e088651bee176c0d281d3046637f46e38e25049a37e46a080530dc2172c2fe803101021dc43f7887b0cc61932432c5db07521c1c6eb81df1b6a06940ea86f30795) (ReplayFast.packedGroup 6 0x17842f687b91bf104561b08e90810b02146bf808b81a602262bc8000810b0b0c00080d307b637cc1e88de1006201a424988471002226c42084e7096e15ea000c0d3010a366c000805b1a82018c6f285e91b8e01ac0d2824d03a5000600082e2800b08ac19782308003034c0008df30f26034c0008df31b36018c1ed8de4800300c46cd808900b6350404280d3034a01ac0318de50bd2074c6168ea305c20b9c12b833f058600141778dfd09860f440458de11afe169c000803f091204aa045c0310b8a034c1e888451bc1022604280d3034a01ac0e78ea305860bbc6fe8d9b09860f447718de0810b034c6cd8db50afa02146bf803f00c2073c0368082810b01840e780d307a237841cf88751be600c42e4819f185e30ac07d8493108e00e440387ff100220144298899113621e43db874f0f2221043c68009096a04540428d410116022416881cb01a204d2168c34d059e0b4419487ed0ffa214427384eb097a12ec296850c810b01840e780d307a237841cf80fb0072067c01888751be6211c3ff88990e9e00240428791100e214c3db806d0b92213c0e58135046605dc06d484f80c2073c06983d11bc221d46f98031108e201443c878d096a0a4c1618dc707360c7212cc50d06520964427487581a601843c9457d8afa36d2171c0311bae0b8c43a47b98cca00c2171c0d3039e0b8c1e88de085c706940e780d300da3a8c04180310b4e0e7c16187b91be6366c069803f1afe0b8c26186ef1bf9211e01c8ede901705ac090801d016d1ee6069879387b6073a12ec3811d01096642f87ea83ab01ac0d28f1b0bc6096412e81d485df01ac3a942a38fde1ee20e7c0311bca0bbc6f980d3039e00fc2e383a1185a1e4c4238d9b09820f24408880b10a62264439883f09ce13a424485671b8e020c00b812705660a8c18d8dfb0b4a17b432f827d04f6218c43dc3850331211e0698579039d1e4e3c9857d8afa00c23c9cdb501a601ac37081ce85df073c1778de48afb07846eb4579807e0eda0eac1d505c20cfa177c0d3007e15e46da82ef1bae15f46cd8069020613cc27c8cf91da515e6069806b0dc10ede0348082839f0edc2bc8db5039e35fc6f28793108e366a3c9c0310b8e0e8426083c91016203c44c8879107e1e4c2738885092a0b4c6fd87031bf9211e01883b709c6034c2f580690f6b0fcc021808285d30b4c174479780ce1b6e041800d01bd0ede0e78df30af236d46f283b71b3615f601885c707421c243878dfd1bf61a54263857d060d0ede6f28d7f039e034c01885c707421e5c6fd85a507ce378401c8497076e1ffc44c880b079212dc36c82c305e237f434a85a50b8e0e8401c8497076e201c42988930db51e5e38781ce8db301a42bd4579839e35fc0188de50b8e034c03587531bfa1e5c6f984bf1eb22044407885310f221cc44987930af20b0c17688851b3515e6069806b0ea637f40d2803103aa178c6fc86650bda15e436c4797839e35fc6f280d300d61d4c6fe81a50062171c1d087971b3603ec26383071022203c429887910e61e4c09c82c303aa178c3da8df88f2f034c03581a50062171c1d082ed03aa178c6fc8797096e0f24408885310e61ed63878dfb0b4a19942f6479781a615ee0a2800f0105073e6f281cf1be6375c018857b10e919862ef85ff0b3d15ee0188d7f0b8e0e8406981a500d615ec6fe85e70cc2366c26083c9101e21e43c98f79110919866bf857b1bfa034c03582fc8af712fc7ac880b113220fc27384931bc2034c02180d3094b01ac04142e982721b7c43d8796839f375c0188875039e366c1748de485fb069417e8eba85d3371c27980d300d2020c0078141030235040d28661089a074c2f18df8839f375c6bf8de501a603ec0e78dfd05de36d403582e91b8d0bbe0f0803085d337940d285e70cc2074a0e7c3a1111905b63aa880c81a700c465781eb1bae034c02c87b51bc9034e0188caf03c636d40d281eb1bae371c2f58c2d01a61dec03c85e91d46366c3a983b5058637f40e78df309860ba46bf816d009a0ff20b6c2ad02da04ac090848901f2211a174ccaf006207ac6eb81e31b6a034c03c87531bfa073c6f9877b1b36130c0d28ea3058622143cb87ef112a15ea0e7cdc7006232bc0f18db5034a034c03c85e903a6093c6fc81eb1bae1d4c6fe8ea305861c3c6fd86651115034e0188caf1bca078c6da81a503d6375c6e380d305da01d47a540d3806217ac1fd80311b36034c6bf8caf03d6375c0e78f651bf6005c6f285c70742078c6da8dc7185a3d34252884305460ab476382ef1bfa0c1c26382e885df069417785e703a13d367b48030839f366c01885eb039e0fea1dac1a503aa074c1708ec682570ab40b6812a839f32bc01881eb1bae034c6bf8de50742078c6da87531bfa0c1c40788790f26131c0d285eb07ee129402683b5039e0b0c09c80f919f30c5c09343b59bca00c465781e31b6a19846e340d3806237942f58f4d01a637f47a883fa81a700c465781e31b6a01c46a0800b07420c1c263880d01a6226c0738801076a33e27a8c031195e07ac3848dd69e9b32bc07d80311bca0e840f18db5034a07ac6eb8dc70ea637f418384c7101e21e43c9813905863d2e0ea81cf0bc63dba3a9c1a50ea53c2e42b882f914220ba76fc39f0b4e3d4a3cdc79b07191f8e1d087e29bef125c6fac39f076d))) (q (ReplayFast.packedGroup 6 0x5c00c812f01a23754336839b1bbe379c02e81371af9017607d8493007201740cf8829076603143ff880504963a9c09a84b505860a4c18e40d19bce377c000813701a235f209bc16b016e048409180b90442150c219851d0d9212aa097cd99000204bc52a870704b104be6cc8dd50592293409b85d90bf217dc3748a590b3e19a43378ded0bfe37aa068c2c901a1035e00383dd07d2377c1cf83f11bce01740cf800119ee03a404380370822057c6cc88491afa00fc041801b00320f9c1cd82370cfa09f413d8201046602ac3ba85fd079604bc06b43e79b32000467b84111baa0b24526813714a217642fb86ff0dd237bc2cf849108063c14529415f882200dc04380e900ba01a41db800f007e05046be817709260ecc3ff8803046e17f43bc867d01ae02ac119820104ed04de182825914d5001e0008577026e001c69b8d451a8634fc3f783e700be34f42d3815f0fda338417188011a5221ac78981e1060e34ec3848d488c370e0c19f4007826e15dc000881107e6111400340f98ace064a003cde91b66377c2e4805d03c2169c6ea839b000e03a467b82e309c2200430d8d98800f36cc6f485c91bbe07846ea839b0b4e01740038d9901f2206c67b84e11002186e436886b0dba3a94071883f039608cc13a827b0402088432f8deb081e186c7868725007237bc7b28d7c907f0b4c3848df09037021c3f6803708221ffc40185fd0ef2035c0558233040209d207cc17709f60662003cddf073e36cc6f485c900d20b8c1db8cf7005200fc04380f9000d20461f384451bcd19c6110867904ed19b6204840f028e08846f541378aee000427183f3008604dc69b8d3f0fde017c1db8d2909820f244078ec30cda118c274466d903634fa2e6cf59097e204209bc577000204dc2d1c4451b6504de2bb84e307e600043f7866d107e017402180010106005400b8069088a08dc6cc867101d2118c0668cf70b9a3d6c07d8deb0b4621ac438824b1d8604dc2758259092a1c0c6f7467194aa096438186710ad637bc52c8a570cf237ac3928a5b108314fc39745cd99ee17346be40f980ba067c0bb80d50282050c07c82c307861edc0e545a58b4a17b2336c577000219b441fc4451bd117c61648a550be2072a336c577000211140f08dd48b47168c33685ec902f01a47994811901e3b0c2744577800201b42bb88171a6d15de1e8806d000215dc6a28d3d0b92169c2708ce10fda3a9443685ed0cce351c3aac5e11d5d15de03683db000215dc3aa412f825e29523aac4491d5e17847004577800215dc03686e10ea9202e15984aa8eab01b422488111d5e17242d385e11b02211c752886d0bda1184422457787a20004036880a82bf3a94436880081a303ec01c849302be0e7c02e819f108220fc75287550496038c6fa81350aee03440e548498072021c2088828908b22244234829873e03ec24983cb0ffe0eca40ec49509d5206e2608a54902f112475785e11b7920462248eaf0bc23812405c4491d5e17846f147ed806e1fb2403c5ab1be9200633885ec8ffb37242618dd28fdf17242ea8de88fcf145c2ba44478fce3702220c06b0fc9096626084c31be108de22484451bd9057e2b584ea82bb159409540ff8abe15d207ecc270a45001e2228441088e37a46128c2919ee377c6be8db3010e0e7c3f6819f00ba1ffc40183cb0bfa1de407f80fd000e035c0af815d046a08dc12c47ed88223c323f5c7050e161a942cf47e9888a110c6a347e79b9607846d747e5849e1f6e2f18ed48e5b16cc39647d586a239ea3ddc04510151b8e03186e28f73069475e47b386a63a0a3d7c06701050c1e1d083068f473bf477d472994ee3ad20b2c14b02c905e60a6817882ff05340bf41b38e3a1ca20cec19d0365059e0a5816682d3052c0b44161829605820b1c14b02c50ece1cf83b28f2b0c343d9417d829a05f20bdc14d02f5072e0cf81ca87930e841e447938ffa1eba3c8c7fd0f451e163fe87848f1b217c42e478b90be20a23c4c85f10390bf63f782fc8ee31fbc3b843c390a60f0a3c3c85310211e0642987948eef220440d477391021e02217c897085d1d7e44b87d489cf228427344879142121a203c8a1080d1d6e45088168af322a42bc410191520402046c8a901191d5e45487da8e9f21e444841f3911e07ca37ec89b0eed0f2e44c83ca8d2f220c34b458190d216022bec8670b011436428850c8af72134286457990921432273c84b0a190ca63f58328897b1f9c19444898fd20ca2243c7e5065107ce3dd81f282031e1c080442f8f160402203c789020102363b9808c80131d5c00443cb8e9e00221e1c75b00110bf63af800885c701a427042d183463cda148c55f1e79095e1d58eec8463156c781422b80ea3baa0ffc1a703fd07460d281d084230eac203417582a605d20e0c1a3038106fe0d181be8377068c0dd41bd834606f20e9c3a70785073e0d4829083730eb42434187834606e2095c155030d034e03a82fc811701d47b1408980e210ba042c3830df9017e02f80651a6d00c619c8335060100060188de5039e034c000806900be350410880828063034c04480d307b637cc0428db50bd200c41e88de1075200040348d7f0926211c7648800810b022c00084d71bfa00c42e4808501a60f446f085a7073e0f6c6f983a900d235fc4238845100e12dc42983cb10e6) (q (ReplayFast.packedGroup 6 0x3ae0018cdd1b26085c71880eb03c639c2075c2171c62000c66e80eb03b63822075c00319ba00b46bb80531ca21c443868e6f1cea125407580810eda1dbc7528ec31eaa13ac730856b07c239b2075c00319ba039c0758d251cda08642d24217842e3942333c04b0439186e34e81ce8bfb116c58645d99072132226ac4d51d5d0b9e2de804f03a5095e049825685c307fc19f4217808a178c0018cdd192a093c76a81d1002a002c10b867d1ce207ac0f48e571c120b9c17085fd067e083c26fc60703fd085e022824f0bc6221c022824f0bc63b5400581d10006337464a84df1cae079470481bd037e085c10782870c35137e18c827a876b093413b439580960ad42bb438f856206fa155c41d04471ddc2bd421d8b6204f615781be81c7100c3044089850e0c0a022ce730006337464a813d001600a41118e7101c634940248047008a39847048d9303b607942d68e311ca2395c2ee8089076a35dc1ca821d00a60aac73680eb01021db47528df5096a125c737870b1ce90aae343827c81c739441118e710052000c66e82ab1c62076c2e781df1c12395c0278e6101c60aac718800319ba015c3888e6f01021db47528f550e1a39d2071c00319ba076c704804f1cc2077c72b802901da39b41cd86871d9a09f411981b50006337402b83eb0e1a39bc73a8f550ffe038c0e582c306390aae0448d77089a176473142238052002c006800319ba078c0f48e311ca23824027804b008e39846c98d250446398c2268d77049a037a111c5a7000633740f48e091ca207ac72b81e31c62325426f85e91aee0ed402980e7042e0aac04081bb0eda16ec7528df71ce904f6739813d1a4a000c66e8c95071e398c1118d770bb239c40f181eb03d238c472b8e511c1201e42f483b50bfb085c15581868bb311241ea8e6c8447000c66e802b09be39c41118e511cda02240768e3103b6015c0ef8e090102395c2d8876f037e3b0c15782b11b2639d43888e6f0ad6207226fc073000633740f18e311ca209343c7438f8006337464a84431cda11346bb82231ce2078c0f581e91c62395c7288e0900e209347658ed505c20b9c2c181bf037a0aac128c20f067d088e0018cdd192a39440448e3103b6077c7048e570b6206fc0de8217041e0a8419f8251071e3b3209ece730006337464a82231c1207a40ed81e51ce238c47288e57011217746bb813d043a137c1da413d800633741118e0903b638c472881e91ce2079472b80891aee39cc2ec839504fa1a1c09e45f18ace066a2ecc5dd192a0ed473980891aee137e03c84de8b4b1a1c2e84223800633742ec8e57044638c40f185a48bb3000c66e81eb0b4b3944738821909d1088e64a8e51044608640de8f3f0b06161415083b51d8e00540e881ff05ce0cfa2d1cf170101088e15582228aef16ec0df44e98b6206f225ac4931be9088e11181868007000c72842a38b7a06fa001c0031c62110473984b51aee0a8c26fc44d1cc512862de81bc85470f5c0018e31088239cc25a8d77027b11247364003896a35dc0018e7107de0f7409e4239843206f2001c2391cde000c6c985c903c2077472b8e091dde010473a84950546398c1db8dad076613040b6c759101d00ce07d8087006605b2151c06d094105b61d0816d076508e625a8d7707b60fb409ece63088a39b2053c041030d000e0538e6300060f6c73740a7800639bc1f68e6d096a11146bb4003807e000c1db8dac800700fc2528e310006398c03683dd094239c2001c03f094a38c42ea83b3101e3b0c26080030ace13a2001c03f094a38c42ea84df07661e1c43988130546203c160880d0dfa0e6c26084b51aee06640cd81770aee056c0b5865f1a4a000c161831d0bf20acc73885a51ce9000e043805b027a072c0018233047209d473982010cfe029c0748e6c89bf138c09683c509be13047188e57060a0b24570457789c604b41e284df007e129471885d5098212d46bb805b0766203c40982c1054617c472b839b04f60e140ae44b580ce020c25a8e3100ce00340208e0903ba39c41ee83ef1cc639b422180df04aa39ca25ac067049a1b6a253c4a7024d12a600e81268947095406f44a183ba382421ec041010510de21b85130879031601c80c484bf097c2f18eb887cf097c3ed40d789461282003c00700d6035c1f38ead1a7d0f9e06b800700d6000469c87e50fd10ece03187e2826f1ad42cf412f8d2a3d5436f874f1009035e06b8007025e01ac1ee8001026e38946e240d1892615ac0684259881218ea097c0d7025e0f6c003806b000204dc2208dc4846f05ac15e415f83fa167a09bcead046d04be003806b025e1ed209ac4a903a504be003806b1d590246303809103fd017e4238e990bd9001e02f80071a71017e02f80d7888a000202fc0071b5e00040038dc507ba01b41e884e100da372c6e18cf30b92372c3f68ea510da169c2f686670eaa373a02ec56708da29d2003c001000e0fc41ee83e900ba34dc6a18d3f1a7a017c2ea80d71a5213041e4880f1d8613a452a846d0bf22c2206bc5d500d20b8c1db8ce1001e00a401f8411028a349c161849307661ffc07181cb04661fa42eb867d0cba3df413d82770c0e0e6411740d189d63a741d9405d800e0f7400085a30002111402e40c589260eca02ec00707ba0fa46ef83f11bce000406b803d05c6366427080150036) (ReplayFast.packedGroup 6 0x2f0a1edc3db18a901560ab815903d207ac60f8c4d1da2015462783d318a61fb407686b08887054c0aa80ed0ae6314a02ac05900ae01546288c390ef63052160c2c11a8e3152160c03518ae055c0ac82c1004e068c0d283e5983e077461c42c1806a0e9c1d4803781060fda01acbdd09a214840ab851502b20b0401a8027074e0ea46278c51006e314c21a841107ca16a433a84428b5331542cb85af066214542d4863a87cb138c629851b0a2a15d42b58a14806f2f740ac8157058200d401383eb075231441f78bc300b20e9c6278c55006e05640aa85db0102039c06e8bf6806b13442d7833d066214540d18599044e00d462a83e50d0218f42d4c70b0e650f9601a8c5506620cf40d182270b3213442d785210a360cdc28a83e5086a18fc33a873e80cb1b0439940358b522f0c01a83dd18a100d62d48bc317ba068c60f8035034a30e403287ff03b231341f48c4f1eaa1c3462e4065834a30e403285d50346307c0ab81551e260ecc7ac83c9182a317c25b814905e2076462645a98346307c0d281db18710b062688013002216a416045db8eda1dac7528f131ee60bd462e86ff18bd16a62d7851b066e16a41ea8c511d2e176c2ff86cb0b3d176e5fb844d18b516a619e83370bae17742ed8c5b04c631444ca844d17ed0b061608c4f0b522f0c3f58c550022004c26885af17ba314c7888411101e19a433a85ff0b3e18ec34987230d6a31742d586628cd3316c2fc8c5318aa146c28a85750ad619a45d7480f8fd616a416085db07e91fae008801309a20fac62983d918a21fac2eb84438886316a3f5c5af0676147c2218c5b0bfe1faa2d4c2c10b520fc462a45a9989e010401f8c0906620cf41138bdd02a6145428f84e3092612b41f78c531e2210445568b2b013e29ba160c04f0086013460f8bc3181207940ed8c4d18721d4c04585dd1dce317c60a82c300aa1c4462a84c3110a0b0440782f5079e3142268c33d066208b44a78c5917ba1344627804f0086307c5e185a903d2079462b8711189916a60218bc318aa013c60f82030a36147c0f481e503b6315c6268c390ea6022c62f84dd1a863052268cbdd18b2253c29085150a3e0ebc2d48415087631c41018c1f009630242688c55095a124c57a44d180822f0c0148f1510121dc40a98a83013e020402c805700aa314461c84d1182931c628a8521075e10ec5ee8c5906620cf41168c709aef3a5c6004d499906351e0a981550ae715cc0c94d4389862ac26a0cbd3008230da69fcd3f009e010c5df4d3f978e01046114d3d85da3d22638c415155926560ac815501c9253e198833d045a14840ab851502b231645ee894f183e265421c8c710875265660f820302ae05644ca8413082a314c6278c71874e009c0d28c3907c62f8e0ed8bc2929f2f7462c8331067a08b4290815702a614540ac81a31da2009c21d8c4f082a265c4a7809f11b52f860ab8159037a068c2c48026932b055c0ac8995132e009a207cbe30826103c5f04be397c6105463846cf8a8a0d8c367416d897e05b47ac4d37856206ea694c0a502cd338630f86290b3d1fbe22d8529014a059c3f78ce09a4f16d42d984aa9a4b0da42a68c250e6a1ad466e47f58fbe1fd267cc6050a4529ae15a8a6a99ef07ec1334ce18a52107266ec6270c3a167a657c6bd0d9a167a430c52d185d08363c288608413083418f8208985f0d4404f8166985b19dc7c04c2b8a8e1b04612c3690e6521a62a6886894eb0d144364a6b8b760702134c6ed0ac61cf2132c269066a0992529c657114522a62af88a3870e1cfa450c53f0e69226e2f381d091331ab414f489786ba1cd244ac0711d95224e3af829c912316dc0de47d184821f44229488f8d3e06e2446c6a10dbd222e09d87bd040d222644082408f830d2c140830f035a0a6c3e0820c910f16dc0dd48838dde1cf2440c7ad0f9d21e60e2823a90eb0c9c14e48738f8e0902438c5bb0b6e1cda436c1ef041521ae30c8535036521a61b487348f831d7c3e048678cae3d0220ec3ff0839217e361873290bb0f0c2be46218c5618842cf48498a7e0d9c2af83830e6a1cf439f8625109121361b3884c90a7146421c485186ce14fc399484f8fbe1ea2426c53f1039212e2f181d09093177c778484583b6384a41ac791106920fe0e282d68b2b0ffc2294215842a0cfc0e785870b2920a63e687e0903b18bc39a481b9d7e114a408c281038a12243e6823c900f0d3c3568113053e1f643af87a1114605a40d980970c1608b2280c5010839200e140813a90031fbc20c47d18fa220aa3f7c7770f3d1f8e3bb841c8b2b165431d47db8096061a3dac76308a11e1e2d881ba8ef3028c065817f1e0e1dbe3b987aa89d7124c2758ec30072201425a4759892600e474f8df48e9f292406a8a448dbf04140e746dd89be0cfa12fc07104bd128e12087cd09110f9e1c485650e79085e2af873c81d7125c40340458ec615ea001c0eb008a000c66e821d1c62076c10b8e08843b01c41f3421781d601140018cdd03be078c72b8e711ca216c412a867d042e06fc18d827a842f03ac022800d0016128a075c00319ba085c71880eb03b608740258e08843b03ac10b8e31000633740ed81df03c6382472b821d1ce1163e2c78ece81d7000c66e80eb1cae085c0ef8e308db716ec0dd469d8b7a013c0de466d808e06f22d2c23304f5)))) (q (q (ReplayFast.packedGroup 6 0x312c63582b518360ecc4068ea5096a303c01f85a8856b34f41db4059800630d40a9815503ca31ac7a78c5880070e3c63a802b19060ad40058029008e010402584d117a2303c0018c7d07a60f546438c8d108e0bb4404877103c6020462580530f1e09346004003856a012c607804117a200a41c78c7500b2000c643839501d6324c1e2876b1e260bd4183870119290bd615a802b1906000c64383eb191a01045e885c7078a1dac78983c9096e002c0ab815505e90f1617682b500822f4402c802901010e5617682b500822f4402c80290d610bd60a08c1a85db0ad40208bd10016011c1768be880070ad40208bd100b2002c0238be90052000c04082ed81ce35da001c2b500820f141c784e307f231d40258c0f09262f4402c80290eda3a94075800319250ad61768395056a32340158c8307d6321c1ea8c7d07de2f4402c82ed181e0e3c63a849300071bfc0b6800285db00ac64182b5191a0fbc5e883d518fa0e3c63a83eb190e16c4198833b19263dcc3ff8f1305ea325417681bf0e0e0aea176c02b19060fac1c7851f0a2a12ac17642b5871e00ac64185150a3e0f345e883ed056a12ac176802b19060f345e883ed190e0ad41c78c7507ae31f42e385a70346055c198833b02b205546078039096a1ffc78983b3183601a40138589037e0aec18b813e856b00ac64183cd17a20f5c63e83ed190e0e3c63a85a71dde31ac15a8c0f0eb2078425f84c1189632540698c1a856b055c0a982b502410f362f583cd18fa0ea40378bda879b01ec2f5838f078a10441fc438f8056320c1e8802b19060f3463e83e317a201641f08c8d0b8e0f7c64381570a36145428f8159128a30d4768804f0b7a26346078bdb03d601c403a8c6b1802306c26d838f098200cc64984af092a28824c6c945186a16f4027802b19060f8c5e883e1191a07ac0df82af18d525160158c8307c62f441f08c5c87a30f445f447eb82aa054c7a744a1928a027c4c64411805635221e8c04908523ca202bc33d0662054c0ac80b9017a011c114402b87a200ac02b8c3507d2323425087eb00d61042250c3d100560fa46468057186a0694208c1dd18950f465e8841107a2313c600406f82ae05640d28079004d00ae02b802b17d2116419e833100de116428a8521086600ac5f4815302b212845f0c03d017112860a9815517a212847a78c6a8943015c62f441180ae30d40ed81e903ca312c6468c2d18d50f4602b8c351d2e019c5e880710821034612a80e080df08a429081530a2a056405e80b7009210ca02bc02b17d2116402b821918b1015e023852102a614540ac80bf094210ca015c09701a230040158be1189500ae1e88bd100ae070c01580ed01a230040ef8bdb18d631c4039806f18fa306c040876b1e260c1c3838c9498e303446bb4c5d83d232325f0c15902aa01c4268824d01b5039612680e48823076c62543d181a22cac60040d188b2148428a80970872055c0ac80e901a22f4462e8c4b088a31f41d4806d07a231d41ee8411191a2f8446b802697c301045f04c5d81a22f4404b806b09a2110463840d1812e034462e803500f2313a62ecc5d18e311246484c5f83ca30d262ec0d1049e29ac627c44518f930b604585dd0a36147c03c87531d5e0f6426e40d19896077c5ed81db18d630d43338c0f0056111463e83d9079e321c63a841101a12f860ee8c3497b7312c0f18c8c81cb05640aa807101c92cee0ee80009657019c74b4a6f8892111463f4a6b80f21e3a50ac15302aa06424cacc3903c6315a4a7c70f0e65204e0a9815503251a0600c801b0bae1a02349c5ff0bc60cdc19d85af0d263c743748302901f1bb426c42ef806a0cf428d83370a3e05545ee82ef17ee039c0748bc318a601a4035806d1a8e30541308c5118aa136c26084438886033c59d444381962b0a177c06700e601bc5e180ed18a6305462881530a36147c0aa81930886315426d84c1150e11bc177480b819a2f623f6c5ff1ef51fae0ab8159074e010c013477b8aea064a365c6b50d491a4e0d28680832b054c0aa81948d0316bc19d851f0bfe167c38687070d4919a635a87328cc70cc419d878717c2012c15d45e986620cec2ee878717c23b9c361804b062e0aea2edc02f00562f6a2eac04b14d515ce26c814106050f6e2da842718590f2602c83c885db055c0a9804b02450b062ff8f1c806b00d402ac33102a60cdc0aa839d032100d602a803518ae055c0aa82c1028204fc17682f118720f6c28f84e30a3613641d4815702b2009c0d181dd183d0b0602a82c10ae6138c0ab85150a3e056462785a9181212b42498923123e009a2d4c15702a6145428f8123101604822b9c2c117ba0cf40ab833102a605641d38ed1004e089c48188f7013e22ba160c055006a315c5ee82c118720f6e0ee81e3183e01045e142c1858231442f484e30a36147c3a984dd1d5d0ef62ff873e858300a460a84e318ae054c28d851f078a171c26083b300c6136c40688131d4a1dc41608bc3150e02041fc83bd05df028457b42c1808600fc62788471811015601a8c5717ba055462a82c100aa31442e383db1786010c0208c4f183e079c0ee8d47189a30e462982ef0fda34f462f87ff182a3c4c03184c707910f6e0f581e3189a30e43a98c5f00b200a40aa84431a7a30542d1830680ab0b040148c55006a315c5ee83db00aa) (q (ReplayFast.packedGroup 6 0x322429080e50a2a146c28f8c03005204e42ed805282b317743f2824f003601d434981d080a7014c5f58c9701ce168c7ac413981ca148428d85150a3e0ad4025838f001638946018c8918fe325c6088c7700a6124c0b640fd8b5e17741d981570a360cdc19d851f02aa03f415a821b008e0e3c00581bb1dce0f2418b8f110cc60f5437f857281fb1774072802902721c1c07e807910ca1bcc75740fd8a42146c28a851f01f904e628d83370c8e1d02097c1530442056405e804908560fd207ec12f03ca2fc422680fc825f2fe42268c62811730dc64b81e50e0e31b2014c02b005203942ee8bb9025e022c16188651dce2f243408138811700ac097870717ae00a43868bd50d2a146c0458bbd0766147c26e80e5039601e43718bc8825f00a401580e517720ecc28d851f025e2ef403a80d31c4a2f4c0e584d907aa11245e541cb977217747578e2517a611345e4412f8052177401580e5177204bc43281d11792093c09cc44d17a504be0968337067600ee3778302805300ac1d98bcd0d060cdc28a833b0a3e2f0401d8bbd00522eec0978bc504960bfc0ec82c9056a0e3c69f84ad09262b7a097cbbd177603ec5e68bc100c21c1c5eb85d305a6130c09c878107361edc2d281ca805300ac01d8bbd17820ecc5e6851b066e0cec28f839504961c1c26e830917ae174c16984c300520a543408740805300ac3838bd707662f34014804d025e2f1a01dc02b17820bd401d824b072b012c15a403b80560ecc5e6815702aa1c1c3338bd7177e174c1ca82c3076a2f1c2d4803b0016050425b812f8e1a04bc5ea43b582ae054c026831702410e5628d851f02aa3adc0a1807709b10bd6015851b066e0bd41c7824b0e0e1cf21c7c04f05690bd60158bbb07662f345e382f50e1a092c15a800b0dfe2f145e08157066e0cec0aa830117ae052416585d3096e170217ac02b07662f345dd849300720e7c5e0819f0d0616bc5ea85ab1eaa1ffc4028f2105da1c1c5eb85d30d2a1acc357875105321c8c2fd838f177d0bb601583310676092c15d821b0f0d031600187eb0189093633c83c4818b00ac06282ed049a0e52176cbc505da2f3a062c02b05ea0ecc0d585b7056a086c0258047001600a402781bb0fca0f3434283b5018a34fc5dc8bbb17a62f3c5e685a70eb212dc2268ead179103161e8805307ae32145f38c73181a039c04087711012031420483d30c810f5e02981eb18162f7c6308c67108e039c35843d386620cec36182ba879b0bd400587e501ca0f321d9c02b06620cec3f583b30b6e0ad410d804b03760aec38582f501ca0f4a17ac2f5179e2f040f08bc487a714846a3851507660ad40278047086a002c3f5802b0fca0f241e6c3cd07ae0f4c63281eb19010f5e63681eb191d0f4e22483d197fe07ac5fc43cd97962ee42248bd28793086c34185e90c810ece3f58d470056092c07283b317962ee45e282ed179e0f642228bc88767351c01587eb049603941d9839517f231941ec844518c50ece6a3802b0fd6092c07285210a36145428f81e5049a000434183d901fa0f143f4424b87662efc5e081d9178905660a9815904950f162f1824f1ef90e3e10d863c85eb0bd41c743b3876607940ef8c1c876730fc0ed8c20872b31a40f48c20849b07ac126438f98d2078c61f42f583d6077c62442ed83ce07ac5df424d979e0794619424b844202da02dc5b7044a06f2015c24d00b601a4015815702a6146c28a815505c600d40a082ed032613bc2ba82f501a6092a02dc02b00b600fc126838e80b7093402d429582ae05644ee89e1004d09361f881530a3614540aa83ef0ef5016e01583950082016c125c117033b31a461981d91891045e08b81e703c2307208bcc2103ba30fa02dc00b007a00d402080430052110408b819d182e302c636805b18ce351c5958c6508922fe202dc00b007a00d42208c6d0b86010c63080291dbe1ffc789824b0766318c3c788651d5a093416184b717f2016c442419d801600f401a8441008201ec0f38c13180a34fc6a085a7033a30c43ac84b709823ab4613419d9a8e2cac000844917e1045e198833b056e30646068c6918662f9c64780fb052a045c6a38b2b190211245ff411798e616b460681530a2a147c2568c85022e124c3ae8a69163a1ec404f819c872b00ac1c7c38f18d2315c1768c3303b21294624438f80560e541c78c3903c231321c7c06b071d0e5601582ed072a079c0ee84a5187d0e5661081e1094a3072015c02b0fd60e540348c14872b1fac1c7c4e100690bd628d851f07ae0fb426c42ed80820ad2019c6830b5e18fa015c02b007a002c50a839b006900ae3f580330056020c033806b00da0bb43408c5314de2fda176c3e518ad00ce01585b7056a00cc0de40598bbe1972019c225006a019c0368c5317ee1114628402b87c604b428d85150a3e020c1f683ef07ae0144033806b09b616a4256805905da16dc15a81bd044a00cc6398c0d18f200ac6424033833e17245fb8bdd18aa31440198c0885db147c28a84ad0a3604b426d82ed05ea0e3c0158c3103ba32121c7cc7903ba309a17acc2303ba31ca176cc0d03ba301215ac21b1121016628f8515095a146c09684db188e310c6208c07005713042498afe800705540158c83071e31d40018c35007616b402c8bd107da0fbc1eb8c87191a31f42e381dd03ce) (ReplayFast.packedGroup 6 0x1bb406086530c9e0e242b2802d0b560514095474186be18ac0db822e8b570304329864f026a00b42d546fd80ea3b52378c0df025d11261c182870bf2199c7a086ef08920214327865307ce0c04181802d1e3a00940a046e38a1e05d226ac54309a91b462ed868a888b14d430c844483af057437586571e820e1c0fa863882df0d7c15c82bb036e05bc743859e80e3075c3dc8071025d097e12f87b900ea04aa358cb9d0d622e02359c31116f50f9631b83e48d6307141888e0a8d5f0ce4197833d02bd1a5e5838133153d13461fc84d107f51a4e19c832f05711a2e3a28b0c8d07033459c468185720aec02581bc8ccf0a2c35c8ec489df0a2401344498d8e1c5208ac35f10c63a44145859e81d32b5477a80e9022a176c27784488cc307146a544ef96fe2dbc0f78647019e19545a981550ca6193c2e48ba508e213bc31485f504ea1a4232ac23106ee2222277cb6f16fe07bc4fe8a010aca0e241f384ef07b22ca45cd83ed06e617a643987988b9307bc1a985350c32028c1eb87c50f121102167c23b059e05e208acad51dea03a42f485c90caa198408a85c28cc7152c0ba41158c52187c32a860b005219d408a44ef86c2152c7488e870b3e0a2c34f833f0806148a08ac4ef0332066c1d38389022a04d2330c6550b86195433a85ff0c8616d4277c19907ce1bb427746558cee1122277c6eb0e1213ba328c6570d1d18e613185a904cd17a656a8ef501d217a42ed82748807100c20281fe82bf3a440af833e8bd32b5477a80e90bd218e432844e9808e13a2328c5f90d1518e618b864706920c2c2e0838d0fe61efc3f887571e0206641f386d50c72030c097812d0ca20b640438327038a2d841eb8b808ca3033c5bd45c186de170231cc38d0fe21f1c5628f39156517a677a85db85b606622d4c0711dcd03a62d480e88b9319e422445c38bf21a3a2e0c36d16f516a62d484488b57008406f45a98ca619dc33a860b00520d7c0cc838907ce3a4437287090c420e9c1d483f28b4704cc0bc43bf877e1b442df4573965e05b45d544b587be0afa208c33f1d2207e42cf42a186be12d20cac0cf019a2cf2074c5f9032a15cc224800308220c5c1af867f109606641c483e705421bb42d18e671c0638b40ed8cd90b5604bc6b982e301d234822d1c5a30b52078c0ee85c1196916a66dd81e9198216ac6a9812f01d20b8c67e45a39676389a2b9c411062e1a2c726864f0ca6212c0cc8e1507ce1b940f181dd199a15cc6e641958bf21c942d181950b5211222d8ce7f071916a62fc8411062e0d7c33f884b03320e241f387030dda0a842d485b10b86381c0ed8cdb0b5604bc6ba82e301d2348a2e1c1e303ba32dc2e0c5ab000d16c66df8e2f03d2330c2d5812f1aaa0b8c0748cfe8b57019c79645a99c522cec73442a186be0a8412845a58092074a2d1c411062e1a2c3278653109606641f387030dca385c72781e303ba333c6e88573836a06dc0168082885710ac23b451f80ce04ba277c3fd07e601b475744db80d63b2a26cc327047913561dc843289a30eec23b44cd819a156c0bf44c387ce016406044b584520a8419f44a58aca0e243a04493823e05d2226c65b0b3d11260608198888b028c220c45f08390f5e30c83d6885f028c079442d8e361c5c2fb8138884315640bf44118cae09bc3454239808e08e2203c0cf04810fc6099855902f90f8e27c811f07c50fb629c8c2e87cb0eec2df43e3877212c20e6c59f07b2073418043df867208ba1ecc6e90de2167a1ebc0a304150f56087827f05750f4e12087c70fe10f4632886550b3d0f3e1bb8778879b0d443f742af8aa20aba0a7c14f085d04060a7810083e71c7c34b4151829e101a046c151011906860d081f287930d4419d425986c60962112c355044903ae2dd8d36807300e407543c58bc21352183c35310d5018e0318306818b16dc062405b8552016a02ac5b900a90ed61ae88a08767153461242d1809e0b421cac37f1df2198439e438f90ea081219dc5371a510bee29b879b1a510bd62af8f4285df14f4239857485db0d141c642dd8a6630ba0b6c53702d90b6e32b80c0858b13340be42c182fe1dbc07a42b5819201f407a42af89ca3a1214ac3ff0a5e143212cc6c30e61089629c8166839711ac07941bb8c723bca0c2c567033105b6050816682bb0e1c32b873a82b3156c39e873906d6191c40d817e82731bac17d413587121594060873d0ca60bea097c38902b903f61b681ef071a0ca4072c2c5047503160238225038102ae210842d0a45022e2d982c0810f0b7419082da810306141c380e080f3156c760817a80b7041430d4055809a04d2029cd391a96076c64f405180e23c9a016c01b1e4500a6001802900a6022c4ca80c500b600d403c805301162654062805b006a01c42db800b037a080402a81bf05620abc02882ef066214546288bf718122f74043844d088a00b462d8c53010217fc33b876d0dfa1ccc12c80aa818b315c0f48c1e811700ac5e1405598ae07ac626405380aa1c1c029405b808e016a037cc3917c6307a014c003018a014c014802b0e0e092c37f82b500960bb2029c51b066e1cf2014c0290a42145407e81590116014c1d48079079e0f540378c2d18da079461b8047086a0f22045c15901fa00a436a87070dfe022c15a821b0016198a029c0fd02b231fc01583b3025e))) (q (q (ReplayFast.packedGroup 6 0x1f0c10281ab05720a1c44248a583de081244ac78b02c122160a5871d06aa214c04f81ef07da1e643cf87c3040a06ac15c827f02760dcc571477b821e1dea07ac0f50335211e1f6884681eb1b0c07a487d83b608ea43dc287174121ce13b839c81eb064c2b28ac51df2191c544809d15662c3c04f835103de0fb43cc879f0f8e1f0c10280cf01ea076c11f430786a60c1c45283d690a7027455948458c9219523e5c60b1de51ee61bb8e7d0f8e05fc120854f128915ce1a882dd0ae51e2e2d5820481cb1e9c3d584870f9a03920f3c1e71c2507ce3c881f28ecb0dfc1ce475996ee027c599472d997632a40f38cbe8c1f1b1c2cf81390bf7194c39d45ad8c9e214a28fc79f0f86082208dc79f013e07bc3e18204813b027408d851f076516062b28e868a3f1b0c04e44db88be131606780f28237046c0cd42c58ab20b12216ce7701ed0ad615a8dcb108a332a15ac2b503c607a46d743d586ea0b02035c06700d6098217ec3e7018215942ef87b882370c6c08d42b59956077465c41c386f609b41ce411b813a0d7c1bf839d056a0d7c1bf81551d2206242b281c30d9e0e7436182590236199c10d8289072a21cc15e42b584e602741af81bb0726064c0a9854d076621a431282210e5a0aa40ba42518ffe064a0e1c35f0d9a18d4398411b86be1b0c12c821b0571027604e811b06f621ea0d0c35502d9046e4ca809d072202741bc81a1038609440e8889509b617741bc837d032a046a0d0c09d06f22b8c12882b505be2b140678d4a8013068400442df838a2b1215ac09d06fa0382128c393013b1d64577831b0139060e14382fe813b02741368182813b1d6404e8aee843b01a428f409d863602720f9c8a7036502763ac8aef013a060e1af839c8303131c583411b993e02340f58d5e820732e46a580e719f502763ac809d07362bba04ec181050e027401d40d3993632840f38ca4813b060414380d3013a01d476a81930236054c2c8835f0306040c792833e8307054c1af825081a702741f380c101a608740974181914202764c6809d04d2050c5718ac504d2071454f80cb03020384695418182662c1a098c4bf08a903d61128e7701dd02764c68ac515c626540c18273161a06245448b0f03020d54497892d125624c40e2837302aa0d7c1f380c10dda04bc36a8647160e030c12187c90f961f3c3e687c70f061f7c3b2878b10fa08943fd809d0132043c35981390bf61dac13f84650aae0b7c16b80f5056a115409881eb078e131417e86730c1e1c940f98580830306245448b0f025a06040e2835f07ce030432380cf1a9a1b541aa81c506e6090c64e87c90f9607ac3c187df1aa21fec16f86ff07a90f7e27c842c851705140058f08836b3df47964183932a27844428069076e060c17181a905161b8400981b507be1acc1ca44eb8b5a13aa4f0c15506be15941f3812f1d22019c04184e10dc2004c0da83df057a16cc34c8394910b0d7c03488850105277633e80c0932b1d645774885836a221208dc35f036a046c15b498d850e1bbc18049458c8e1cfa3dbc069028908ae3db822b0b5204ba450c84b11361cea448c06900ce04aa3acc38b0eb104561c3811490eb1bbc1f347599dea1d640ebc26f03ad1d663ac8b0e8927151c249475990ea0a1c18b8759126224b409a819890eb06642e0834910ea22261c687f10f8e2b1457181c50182191c0678242910b00fc15b487586222b8a439c0130245040e1448103056d21ae317825890a7187c071484785ba2eca406c45905810f7e1af83df056d045632d8659022920263778f450e6520163238f408fff1b0c1d94503812e028c0ba854b17610ef615e82bb0b6e0ccc1de863e880f2e1c5bb81ef0f8e140c5af80c10c8e101a09ac0c10c9e04d23f7c465099a1fae06686b08fd318bc43445039cfa032c167850302fd1f167bb816c8f733a1c77847b7870e196c13185e7094901c61c48565109601c425247b1814239e23cdc46501e51e3e3168ef28f130d1c0b64407970e2ddc0f784068f030dc4266477b83560af23bcc26f03ea0e1c32b815d0c72179c74947718622278a3b6c50f10a51dae0fc833e8eb30d7c0db86c705710b3e0a68e7d0f8e0b3c09d4663816a198a368cb1501962c6a359c1b70d8e0af2358ce8b0f55192e07987650f89095e12b8b6a82e71d5c3e381c5062205ca30bc37702fd173e16f81df05b10a1611d8283864e0b7a046cd57112a382a017c0cf06e607bc1a9871d029614e404f87d507da1e643cf87c702761dcc3e1823b04820a0c14280ef041608142e781c70c9610fc30b802f011a2172210c0cb06ee1082345ca750b571f0c3cf40fd8f5639f43d687cd0fe203f212fc4710c621a2212bc3ed164905ce41f8327047505be0cc819b15aa03a434586d1089205bc1b0838902aa03043278173003a0a24170417387ce1bb41c485650182097c32986470cce17e40aa83611d2217041a485ab0b121b1c38d84f9037205cc12b82750eb22acc35980cf03de09043e487bf07ae1ac46708f008ebb1e2c3fc47599b821d4671c81dd1c15095e2db82751e021ac455986190146340a0b9c1730a46095c21282751e0108de71d87251c7905be1c4815506be3a442b286670182066c3278653046e05bc3638135004a16aa11bc3890cce05541af8e9106720a242d586c7036e08dc3a045ab87ce) (ReplayFast.packedGroup 6 0x9c434c830f050208cc04d834f089a002458b8b15035a0dd4266829d0ebe1ea2004c34f061e0a042e7853902960d3c38e82811342267459c8b750b820dd4266861f00fa01fc3d380990f06227c24387fb0366044430680088b9f06b42e783ec8d33026c5cc8b21172e2d9c04f861303e50b7616e819a823706b408d402f81362e644e489cd16422e240178b788b9f224c3ce4577813612ca017c02f16cd12ce571830f15a91006200819a889b0e1410385650182186c08482550255100e2018b8906262e6a201c30f06222e32200c1c305bb0b740c9840103da22840608647161e2b8c38e809b158a0dcc0e28ad5069e0c3c61e8810853f3a6c14f440182aa026c19f861b0212007400b86f0877b003c00b808285171b142cf41f38a720d540f98224849308b411480470aed060e00f8011017103d628c8434813b1964226409b813a1ffc04d409d813a066a077cae30c3e2a7a04ec31b01de0dec04d8363013a204c1ce828b050e021410382491e323b1c0c9873303060c0407a86bd0d9a1bec201428b81de0dec04d8363073a100404e87ff0d9e0d8c4098e9103261594152820701820a2412a812b0d860964134828b077910be784842e85770aec02582b881eb05ac07a442d88ca117c5d7424986f6143c28a82491df11006077837b01360d8c138827f86360e72074c54308761474259409b81d221d404d420782aa092406040e9833203bc074809b0326054c18a835707020a1c763898c813703bc04d8199013a03a40a7c2db04f9026e58780e9013606240778271013a053c5598b0d15c62a24309809f07da1e643cf87570f860f9c06087b304121b5412a8323064e04bc09681e505b1053e074809b031203bc138809d161a2acc54484650859026e587819301de03a4138837b07360d5c4098699161a2b8c134809d1566184c1a9871d125624bc54f8b0700fa01fc0a683750c3e15cc2ad8133012e026c05187a70f521e4c2498af90f7e227c3ef8b010a9614c423d81750366143408786a70d561aa4200820704fe173c0a786d710b91a6607780e904e21ae2216c09f085a0fb22e0cb3916d61a745ba40e9961e1a642e0829301d11ae654f8ae3161a1a762ad80cd08ca0f5234cc31b0b811a061dc8eb08b831a042e08ef48d0317042ed80ee8cdb39f42b94263909e0b52028c26700a2098a217c2b7085e06f20e6c2870d8e1ae40e6461f819a119435885728c1f03345af45c181de16ee1ab8eb28ae70dd426641fb8ae6099a047c08f016e00540fd8cf70ae709842f18ee689bf0d8c42f423b84762c5c0508b70812b025426f443f9d22040e2a6815310d20bf42ff80c081df040c3ff80ef03350a962a48ef30c460bf2077c31b01dd08ee04f8b2c820703bc18b8b0f01de08ec081830b054a0d242e08888854b0624577423b81de0c6c0cc410381de02740c9819b072e0c541cd8ab3158a2b8c0608389114202740778103161e0304323837303de071470b823d0e4e1f245448783185d040e0aa8389054a0cfc048860703fe003400a80950106071408140f5885e19b415b40ef81ea0d840a980ef0a9a21a411d838901823a442ff82fc86531d145ba416f8706220a077c0ef06520a4c0b78b0e885f0adc2dd82ba865303bc577423b833203be07a8189153e03d40c48195013a03bc562823b15650aa60f7884481df03d41b080ef03121e3c0ca8a9f158a08c43d58773013a2acc57c845f085d03be562885301de03d40c481ef153e2c340658844840f0ae419f81ab03da081a11dc1ef108a2c32077c0f503122a7c07a836110a608ec04e80ef055209fc0a68b0f158a1c741a981ef06ee08c4183c7ad065103be0a680f506c206241bf819510a608ec04e8b0f158a03bc38e835303de0ddc1188655012e028c3d3864715f2121c77c854b04fe146415c869d08750aa615c85b70d0108ee07a83610312054c3538ac505520dfc3b28e910cf2065477c873b0a9e1a6442981ef04762d7c4bf830716b2187c307423b83de054c1b08e910b661a9c04e837702fe1eac3e6823b126215cc30f81c507b22b8a201c175005a3cca154c09d01ea0d840c48153087e025c1bf8853014620345ac854b02ea0aa419f8403087311c421c480d887e03d41b08189158a027404b837f10a607bc0ca80e109261ee444e837703de025c3538b0f0ae62c041a9854b0a62156c1188655036605d43d58647040617543e68ef91a7608ec28c81df101a10e2077cb0f15662a7c1a981ef06ee1ee4118877d0f7a1eac07782050f9a21f221fc6c9013a03d4562818906fe09a40ca8b0f15662a7c5808b070e3a07bc0a687b9046214c423d85590caa1df43c9850d087e03ca439c5f90d1115ce5878ab315f207bc18340f581ea2a22203c39d05bb0df40c940f583360b74203836301ea1b3c39887330c1615242b942dd813a2d8443d809f080e0d8c07a86cf0e622e0c30582dd0f3e1f0c10481ab05720ccc439487b880e0d8c07a86cf0e621e3c305887b0ae7214c1a8809f03de15cc442c5ab041521ee07a840706c61ccc29287310c161e3c367809d16c22e0404f85730ef71e7c3bb8440880f2a240cd8ac506ae03d404e888516ee1d641a881ef112a1dec43d8373080d1dee1a887990f7a05843bd8204912b0d4415c82bb0356043c44a4885958a0d5c07a835510a6027c0f783ed0f3e)) (q (ReplayFast.packedGroup 6 0x9dc08180e1010a0b9405a8663087e0c141808f330212002c09385430bfe3dec27c8718887f1f9412680170a86210c21d43bd911a0cfa12dc6d506fe3b743fd833f04b607d477c8b6b16ce2ce42b1828105e22dca184c69715c50bde0708d5a85bf03345a5420f8dae083c2cf42dd870e054c1b483b30d7e1ad4748833f0d5602720e8c1d1067d095e08181988477007414686dc836b0e240a98369087d040e0038189036a001c0c4838902a63a440818ef484570e2443a821d84d205120e8c2f70475036606c81d10cd633540738d6683a3334c0738d64836b0da477a40d99a1619ac684408d86da0232003c0070335025604a8e8f0b6e06fc006800b01b902560238f27037e005c2c381ce800f001c1bf809506b20e7404d831904d2064c40983e701823a4437587090e0e06d40e8805903ea08ac19f82610d561fec06c8139077a3abc26841d18b0a1dac0e881be836b001c04a835906fe0e740c983e70e0e1bac4098e9104d20c6404d81b503ea08a4113822b067e098435587fb0d7a003c31b8f2a836b03041ac837f11420ad410e83bd0f6e06d4097421b803a005c06d420f805a008406d40d381a607ac12b41f39a7635940f480d2801306a4011801902820c22003c19b073607cc04a835906fe026c00482df1006001c10d820f037e225c398800f0a2a1ad40e7833e800f0254004826d03e606ec00382dd032a038423b842d0002079465142dd81c20b92003c09506fe00240f982df04da22840dd826901c220340ca8477085a0b74003480d812a00240dd82e4900718d4226c6bf0e610b960ca8477085a358a16fc1bb04da1bbc7a08f45112e06540708477085a093410d8d6300020b760ec8d4e83e70e6c43a809504da01c41ac809b0012019425980a903e611346c282df15c5025604a819a854b055474882a485b30dd4187828105b1025604a8192847704243fd409585ba0d740aa837f1d220a9405e823b07ce026c36d8095073a33cc38180651a0a02a456a829919d1025604a839b085a11dc2598d06812b03041f3815506fe200c1ce82e50129200e2b280c107ce09dc12a820705ee04aa3fdc6a1039d1fd614082f186ea0b6216ec09b15aa2c345878a8905ba2aca172c2e505e20cfc12d812e812b0b94178833f012a04ba26cc4d9107d1f66414823e8faf0d9433142dd835a184c16e47c581960b02226c44d151103a63ed80e88db71b6c4438730807f1b8401f8017024d1bce37981408f670d7434cc3790d311eb6140829e8f430d740324795825a1e523acc6a70e2512a600684a88e4f1f14266466986ce19a237dc30d0b611bc673b84da811b0c3404645438a860ee421d4329812e0ca214fc34d053e100236bc01f0032036a17ec38902aa3a4417e87348da3186c366c01d002e037a23ec6ed08f90bf631282fc8a0b09043e887c90a0a121a362c37310051af62b283e70d420e5201ec34d08023a6c01e46b9851e0c0214ec28105391aae2cd8025039d1aa600e800f0171023e36a808e83770d9c0dd469986320e72032c54500c919be1ff845f08a50a7e089829e8c67037c09544ed851a0c0a23ec4ed08f91836316872e88070c3420145dd8b5204e225ec8930979173e00f8011016d16a62a485a88223182c44b4101822204022e0c35d0e6516a631985778d7e1cba09bc5491de61ccc3118633026d11fe360872e889b044c580433b90da16ac19d41d18d420742203c25504f1100e1b682ec87e30cfc12d809487bf13e438d424583de1ee2121c28f0d6e11fa018c245006100260c98875001108fe1218323047d095e0f28d44846f1a0428e8f04811f1a9c38b40098012066a046c2570f2900f60898898805f1b1435b809c8013002404d835907320234004839906b2026c0178b21164a2c5c18781ad1b821b6c4438236805f2b8c004832b065e00bc1ac8399007a0d04187828107be1e743af8ab3035a0b74392829c807b026c5b3809f0aee340479f808f1b82002c01e81fb198a07a40ed8e391c1617742d442578fea0e32017c02f0335046e362871a805f002404d8359073200bc046cb9917420c3c1f8402f80120e6404d802f16422c6c59281c5061e023470580710da100be00483590aee0e641a08193005e100c5bd8b6b0236095a201cac5038a01c47054401869a14cc089816487e32e645bb8759035a340479f8dc087bf0fb4559438f86ea0fc2194c1ed045900260cd800906f60e7404d8193040e03041f382550d4204bc08481ce85bb027c28f83ec801300240cd42a3809e0a8a004c009161d05863ce875f0535002657180090aee05840f986ad080e0e4c0c98155114203047488ac5038a1c9470f85ff12620f7c58042d98266156416c884f02f907ce04d8ad483a3003c0e74161801215dc56281c51c42226c0e885dd0e29002616e84010d4e026c0048b8916d62e8412b8b25069e06b404f879f0f3a07cc3e1875f0c260e3c5cf8403013309c475940098136100436d82dd0d4e00240cb840301322e645bb8ba9050206b41a5836d071a3a2414e40998136100c3538099089a37040d68b6f05b60ca204cc2db0d310026353809b06f60e74138869905020c3c0048b770eb22ccc5db81ad06960a7467a8c210fae1f6405e87c30f420824102884702c219bc33581ed021e00046ed833f07c20fac30d810d1d610026353837b073a) (ReplayFast.packedGroup 6 0x238a003c9170a9a15142a4802500260e9c00380a1014a230414a8e5d075623bc43581291192044c6c743ab81e2197c23b429581420294460854d0a8a149420a840d052a23bc1d580f111d215342a2835d0a4a14542878591004a006c009859b06fe3be40b786471dce233c1d88129039e361c19f81c503ea231a1d8c6c306361c6c2b685eb10b621fc33943ab81e223a40a58113092e23242b686c310aa322c2bc4295804a004c435862f025223240898d90800f004c2a480210a9a02e439180f107520e9c6878d1307620a5447480070cbe17e43a68d1b115a171c43785ec852b14942b683a700261524010854d0172343c5f2814b0a4a215442b85790f06102c68e872b1a3e125c0b140f1908e03c4431853f07560cc423f873481e303c42cb8589052a0fd423783ab0c76203400143f58b2e16242af85750a7a18ec29d829501e21714436859100260e9c01088f5116e237c05c88db101a117468b86dd0e8a029438688d50dae230214ac0f110c617142af85970b22006c1d583371d2e1cfc32e81550b2e162400d8013004211bc31d80b9000600d414a898b143e03345ec80a112bd0a56429861104da217a078c5c50036004c0108a410e3a25641aa88ef01e211bc1d58a1b0172055474b80a110162612078c8ef0b8a25640a5855f0752004c1d3802107ea15d403d853b0a7a28ac50d80b90142117c0b68d0d1a2a34443cf879109161dcc14a844b01e117160a985410b8921ee1368ea090c70ea41d3886307e921b61d383a907f2218e00d80130105217e4f987451435217629f80fe90a7214c50d8619134d214e3088613132d203e36181288ae31bfc39d456f86ae1d921d6c563101d0eae1d583ad0ae215bc291484f83361b7e1ab86de908f0ea400d8013074e11d404183f4901f0ea41d6880e9003028440048458eee105a2e2c55f1d0d169e2ef86791ef9017e2e285a700bd20fe2c1858d0c7d20ee16e805502e9204e29f85c0902320ec2b6413d809604f2406c8f50c22236a403c72515b1200e3c881a08ff7207c3c883c88dbf0c6c04c42a7854e1b7a03ac37106860a041c680750fe10aa606a82a88fcb0d8c29f885e8f6f0dfc39e478786be218c3b5865c8ee31dc44fe44e9843213a2396ce3d092238ca37bc10f09611b767328e6b0922397a36bc35906fe3bec1ce826d0cb919361ae87308b97172c32645dd82f20f9c31185dc89a30d743c744c98a5a149c53084d10992298c3d0874914b91af61c3873a899314b4268852714c2132431681788d6f188c07146ab81aa206a34bc0d5108907ce1a6816481a7034c0f94683862e2632224c31708910f8e36483e28cd70d9c40145a386ea168a1e2c07707890cf619e80290c160cc411645318a62201a331c3731021190e1b5833e8c2f331c0ed8e0e8c1f16e40e944318196185a16ec43105b9169636381b70b7d147e00e800f0175129e0d184a68a07153439b44ef87ee0e9c1dd859e89a314ac2968a6489270d8424944c98a5a14a452f44b58a5a1f52259c34702cd129e0d3822888ff182c014443f95d613945764261960a1394585404f809e098217dc35105f510b62a58432883f162c2cc864281b7003400580da88230d7c208433b905e1262172c52b0a5a149c59842df8f060f2216ec5b50b490b561c186f70d7105f63d2817c854b0a9416e82d503ba07a439642dd854a07ac0f0872c85ab32b40f18db0854b0a9416a81d903ca1cb216ace1d03b6334a152cddb1b72077c659428b85160a940ee81e919790a9665881e31b6d0a2e6ff8cd703b638aa130c35f0092013425a425b84b6382c70981eb1971096e12d8ccb03c2331212dc1e303be38e212bc36102a63a44277833e848f38441648da2846b0dcc41f42158a5614a42938bac83ab154426441d188023ddc1c7407586ee053403a41958d6e0a2a0c3c389054905e62a2847e8277029430a851f07910446195873c8213029430a833a820707146ce40ef82aa074409540e78b6618fa06cc1ef0479034628a8111005102562a286bb0e6501d673e8757027605e411a82d480d304cc69840418b621332016c25701360dfc003835b0206054c016804100d209a40a1830900ea2c3404a8d2d032a07d420f826103aa329c07380ee812b001c1ad802d008201a41bf826900ea0804185810302a6038476e81f504b60cfc39d809505ba089c11480b5042901d608183090286001c5598ad5035a365407588871e7e1f6c36d8da71b4a33c4392850280d30e6c020c02d06fe001c1ad810302a60e74586806904d212cc0a183091a5e065416f826d0d0606b46cb88870f0e3cfc0c3804101b101a607080d1048e3b74797873a805b0c64003835b06fe0e7403a826d010a054c08186ef1e8200c432c865b01a2093c19f83050d720a340a0800b00d200b40c38b0d0302042417285f701a50b960668a9e830316bc2d987148213040c00388690bee07cc34181090c26183a084ce1f1caa07746ee4075800e040c1ad808506fe0e7413b819501c21bbc0b78f411e8a14641728075060a0c040848141001601a40c086710bfe3dec0ba8719094e1c520c0c007030210b423b8ca303be353a0c0c0b50cc6150c093407584ee1f94535824d0bc6002c03a865d0b0a181c0df822f016a10b423b8d711a6206046b542e582de14643778f451e82001c1ad837f073a))))) (q (q (q (ReplayFast.packedGroup 6 0x162c008847d056e074c47e891f123214bc08980a119de05a4675818d0f06124448987f3053e0c841c642b78a7e1b0425782b70a2e1eb623a857488fb060c29f81bb11fa15842ba84270dea068c481891f022606b4673442782f21b0421384b08307004400f80b70376060a15bc5990b1601940bc83670c7d0aae1ff82aa80eb0ecc4098190805700ac74887ad122623dc15b80230022048c090801907120e1c09f88fd120a1f1448f806512761c7423e8925026601d223ec56308f91f160d2811303a236146bc892505a61bb46c647ad86fe0cde0158e9085ff242c1868912856f0c3c091890a8057054c09182b7121a242c0d281a3049600ac0d38019061e30840d6890309c208ba15bc33702aa069400c802303520bfa091c011004606a40d182b9056e1b2409147a382a60da474846f98abe294a17fc2ff0de71bcc18046f591ee027c48146098dd61b9431981788a271874289873f0a1e146439a832f0c11144e19583350e6a144c30446b787b23ba2355c30d0f59165622e859487c311dc1f0843a8d3b11842318a588bfb159c23085fd15f514760fd84f5802a002c05c44ad8a760ee475584f50a3a12b21d5c3ab02d90b2e16587988baf07f435b45c5899a118c3f545338dd6196c35e4447888e1cf2162c6d50589148637c86f5087d10ce2aa8430882b027c4428860881f139423d856d1e161272198c55f0f6d0b362b1873881cf153443483b30ea6039a165ce7d04610b262af853f0e7a111c39f427d8d5608c2129c53302261712103c881047d03d616682c91c31019e6d482cb1b39000e07a83e90bae007c0d181a9002216641f7825300ce19740018331076e0e6413e8367040e103c47588f10e8a23421dbc3b7025d103e21b80cd081e287450b874513dd103e22f8d6f1ad21054671433186623dac13e835b016d081e4c089870e8a25ba001c1a70352007c03d833f040e145428d81530a42000c0b7843317c2103c46b8973142e1a744eb463b805a239207ac3e907de03d2129c25306fe09ea07ac5ff0fda0e1c2d780f50f46087c37f86b50e7a027428d8e90843f1ccc28785150e7a3a4409c40f58c7618f410f82211e223a4409c873d0a1e03d23d1c21f06ba09f2033c06704aa1fb413b827b06b23cb23a9c3670cd219ac39a8625087d111e2ef87350bfe111a17ac6ef05e91d462ff85e1087d1cae27d85f90e251aee0328179065a0cac762873b0ca618ca357c0cd07fe117c03c417d8aaa05f42b645dd80920b740e985b90e6d024e30080930421001e00385dc8823001c2084257800e095a04ac007012906560038194826f001c09b41cd800e073204ec007013900be003802e822b001c08a415f800e057a343c0070d5d04d600381348273001c09c408b800e022a310c0070c410f4600383d087b3001c1ec4395800e0e52332c0071a4918ce0038cdc8c2f001c670459f800e32ba08ec0070239165e00388488b23001c78e4589800e1aea2c0c0070f45111e0038ef0887f001c2cf4027800e009a21ac5630dda1ce2068c0d1067d103632085b508690fae0d68208879b10fc57743b1801e3d1a1d4c00705aa0272078c8311031001e078800712610e9e2af873885830c5476b402186fe00820f3c4470ea207640f3427f86fe1cea133c617000103c627d80f0842706b467941098aa615b2029c5550ad900de1a8810880430d741ce401b8d6205fa009c6150799001e02985670752006c00983a700420e241338213071609a40c483b10f42152423b89371252248c48e88fb04fe15442728007058200da1d8c0530b2e24da109c0210ace066c2b28053081a084a13fc4670761084e1098a070e8e2902109c7430b0100961ab827e804322cc2b38901019a06642c880530426008400d80dd0e562404012837f04d205042c48929122215541c781330f5639f43a1876310aa24fc1f587a109ca248a2c4c37f0dde0c64181832d0b110fae699856d07d613fc69a866508a5164602989368427014c49b89010e56084c45980530b22165e3a1893e8b23008400d80dd004a245c1bf835d019a09a40a089290b1234c409989108b13165c2c886ef1e820c6434c8305049e19722c0c74914190b0638283e6854b1ddc42d426782aa1602132c38904d1078e3b1885b0ad906fe73e838e837b1d3411840538e5622cc31987c51202154c010801b01ba16442c4801300a609cc13881bd1daa09c406681bf05820ddc48441bf80f606fc6a7839b0d0e0a920dfc1db03c600043438d4480a7006c01080dd04ca004c06680831212164400d82651daa162400980531a9606fc0e2856f122109961bf865702ba099c1328753065e1d92405c22b025d1f162b381990c67009400d80210aca0b6c1c4822b0c651e96067866e8e9b1e942b6472b88c622ca2b7c3150add1b7611883ff01aa116c40d46d786ee1f12341c065024d195631688688bd70d9c31787308b8f0d9c40e45c5880220d424e43f1839e0fc22cdc1ef092f035432a448f8a8a1236317889684cf195c133448b86fe09a223fc36902e9112e2a484de80770a1c1c1803a881b054c2a68e8688170a1c18a83f586f20bfa1d8c46d11b50eb633f80c0875719bc7548798852b18641e6412987061a0a003c5451246004c2a480210a9a02e42a28025074e001c0948d0f091e1234677880f1a3d04a623d80a1075a) (q (ReplayFast.packedGroup 6 0x64011880a816f03d405b80d112260aac49d41178c7602fe08b8747017d045e5048749147903d605b8003834a068c1cd83930732137428d873f0496045c001819c816f02dc13980f50706183417a8875032d03d605b80d10c2603d4177820f0a0623c2177c27302420d940cd420f8c260bfc07a80b704e6083c3a3834912f61dc4020420f88fa02dc13980f5032e128430982ff0b3a162c2cc8593041e03440d289b9143a261c4f58a3908d207142e28d4f012e1a1424840f581a2184c30480df02b624ec31e82ff06920e343f88e7d05de03d446142ef85fe0d2431e838d0fe239f42e7863d05fe0bba31ec31112190bbe1a482ee8c2702dc13989128c1b054c1b28e908b9f08c445c44a1816a18c424840fd8106092a05bc275073203f42cc85930b1600442ce801f0b9e137409080b7041e184c250860c8c2709d41cc84dd0a363be42ce858b0b32164c090820f0022007c2e780b7073603f40d281a30c2625840658bf517e207645fc46138c8e07bc30984971281184e04f860d88fa2f6207ec0d111e222f4461871d06a61834468874711ca182417a88b91196053406a80fd0461183646188bd03de0e4c1cc84dd0242146c45c873f0c8e125a304c18b01bd173e0a9835b09b9140e3a388e48923069c0d18365045d099e0d281a304cd0be6425889b0e710bce34785ff0d210ac617c82f3067d031615880c486071ba41478302823717dc08d44258a6a0ffc28643818ac206420a2c26f1d1d018e1b48502801f003c00581448073018c7b3803886f3182436086ba839b0c5c0e6417386e605ca19ac4630921070e1ac81c285830de4160403b862e00ea167c3350d0d024e212809281cb0dcc072428586e60b3a11dc3730509055e0ab823a839b0e040e6408d868602321ebc35307ad0bf61b382fc8ae30a3c3524447888e3be2004c1a5001113760d381a906fe0cfa262c387067d080e4f3820313a512d61b886fb071d12be35386aa88ff0c3417d447d819e03344b2417188c61312068c0d106ce0484203817106fe06620b8c0d106ce0484203847c81a3101c008801f01a202dc0b887a308fe04840cc447f872600d2068c40701a211fc0cd4491819e12d223fc1b5080e03440cc447d8f46064a1e7c555079d08ae1a6816c81a3069c0d4835d04560e4c068441188d61ec43c444078fca00aa115c1a703460d74113803482d310cc06586b082cb0d1c29b8164824705a44e540df81be13c4015822b02460cac13480de845708ac06f802b062e0cde2ae80190046099409f84dd0a221eb4037422b8dda037e1c580df032104ae38487010579037e095855f02de006401180df028a04ba095c3890b3a0e2c015858b0b2606a40aa8411018204ac49d801900461244115812f080e004400f80b70032020c23e809f066d11f63a289a2886f11ec129441f862216c2095c95b02561d144aa412b87160064011819b0322158411580df071204aa090c15502410e5e3cc83c88723152430642ff86e20db44b542d38e120f9a101c74513d505a63a389d082430e24748410988c6042207ac4cd12c903b62a6847e817f1d0c5014067817e03b40338d9e81db0b4c07a8e0a817f38fc07a8da8806b0dfc00881a7003206a400f80ed06ba1e8c19f8029006a182c77980be81db03b40d3801903520e5c10140ed920603b40908169034a068c0f3835b0c16173c1f483ef0bf210dc17f8a3d0c2a287217fc6190c26285a101c33f02a6173c01a40ed82d204841cb835b06ae069400881a3003e00ac10189a9133e079c05b88bd066e1c943a180ed0642268c33d857084070d6c008801f040602dc19b4203834a068c10182fe866f06940d18cfb1932076c6794121834e06a4090833e82d305a445743219ba2385c0ed8cce85ff32ac6e081df1b5d099e6e08cc503b6382a0b4c0291d2216642c581690c7a107c238835b0022007c05b81a503460adc1cb80ed19e633ec0ec8d0081db06940d1826701da331465581d919710ade0088019010505a60d281a31b9a38541cb81d91c7504860088019003e054c05b803480df16642c9873d056e1ce2015c8af00560c2c0378121069205a423e837105df0e3423e8371064105a6485812100de1d140b489328243048449d406f8056244c0d280110032068c1c883970736020c0378e908057242c177818f031a0cdc01581a50032008c0d483790de60bfa015c1a3121a00ac18783591b8206b4481433785de0e641c9833685df0484177893a89231d1447542ef85de0aac4894427819a1e6a177c913115e242c177842708fb23f40c588f6884f0d3c1b882f5121a0fd6186804086431fc473e84cc85df242c0b4c55f05ea294c0b4836d06de26b20b4c34f0abe0bd40b487830fe60e34186890c82d30684200891902d20bba17fc1a503520fd206fc019003e0b6c06f42b7870e1972155c7451265048627d812082d313dc48f412182421e8c61583690a7e00440118127031605d40b488fd012e0dac45787ef1265060e0a6855b055505a6008801f109a1e3c05d412192160044011812102d20adc47b891f0306044c0bb8019003e22bc20087991cfa037417f80cd06ce1bd466f42ff834e06a406684cd17da190a15bc53f0d8212bc15b87e682d323dc0b488ae856f109c15b416980460044090890b02d223f40c682ff05ea24320b4c183069a) (ReplayFast.packedGroup 6 0xe841d181e30daa075441c820f127a1c74273814d04d723fc3a381891229083e1b481e5125e0e841d281e30daa075441c882f073e0ecc353849900ca24820f1c26b127a07944978551074a0e840da88ff03c60e0c107890e83c70da40f2892f0e76191c0f181e5125e118422d89350f1e246a0f1c3a10746078c227426b83ca24bc3a1893507ce057447f890711620ddc067846304d5074e0f2819880c7159409c404d86d215342ee80ed009a01540e985b500c50afe41b86d503a90ade1d083a308c6033c2b6882108a1021e0e2808681e30e7c1d283a301e108461d283a1042103c6297841901e2126a14bc37704ad091e1d283a107460a5c066855b064a091a111c39f074a0e8c0a580a104450aae36a83a681a31ad40684297819a09aa133c36f06e2259a108c1a50bb1024e2a081530aba0ecc43485b30c3a048c1d3865300ce00e434d8093042212a4076425781aa09aa101c387023907960f2825708ea0aac101845904ce11bc50c82970316255a155c1e504ae11bc22c82030556236415b874511e50ade1cf853f05fa062c45f88b5014a185429b841b103e1e4425942ab83ca0aac101825708b20a5c12b846f12350ab61c085748557062c47c425789f622c412b82ab0406246c22f8296855714f407f42578abe15d42a088f8840724540c681e591fe05340f282ab055a0adc22c846f08ea008c4f8855b040603344d8826b070e0c9408e825706d2252a15bc1e509f62172156c02311a50aae0f284fb07420e8c42e845908de0aac06688d90ab6080c462838711520474323836906ce113c45a88bf05be208a155c37104d50a5e1cf83a30f1214dc400426b87420e8c2ad8ec102fd099e23a88ec84af0e7c1d283a30a6e02842bc8799102a1e2420c846b1409088e111841884970b1c24342478f6a15ea0f2c247124e24f427d8269070e0794483424789f624f412385250a6a246c23780fe848f1c742ac814d074a0e8c2868793071e0bd4487421d874a0e84107c133099620f43c9838e83cb07942ad814d074a0e8c38e84e70a7214d4107846f08ea253450c8745031e27c2107c3a3029a07942ad83a50e3a139c29280fe8407156c06a83a107461164228882b0f2608c20f2c7a70461076e1b186c31011073606780cd167d06a62a987f10ff23aa43c6845309fe15b20d3c37310f106961d183a509cd068e2fc847107f9067605181ef0c960f5a09cc37f06ba152409c419786361e840544195832a33440ed8dd8832b07640ef8cb0829336dc0f28e1a827f16cc30080188007000c1bc41398006111a09bc0030d6d04d600187508247000c290412180061d4a073c00301cd047600182c8822f000c1d440078006001a08ac00309dd025600180948223000c0ca40fd800604da07dc00303990276001809c805f000c01740f5800604d206fc00302710376001862081a3000c1e840bf80060f62041c003072901be001866480cf000c31940618006185a01cc0030b3d00d6001811c8057000c2cb402780061622011c0030b010066001843e8023000c0134009836a0662001c0d10006002401a8359094e182c01484dc80130064008803900121bb401181170bf213cc18e82b30e25008e376800909e20cda00cc0110ac61bb40378003034a068c2fc81e6802324940118061002200ac18b830b12260bfc49d8349071a1fc473e88fd071e2432008c0190006069400881a301ba020c15a40238b2600647578061000606940d181e7017e019c06e8003034a006401181a30bf213ec17a81490406091c18889f9098236540ec8d9c80cf000c030803904ce205c6cf859300323abc05f806709f638dc2608003034a068c0f3826709f638dc1f483ef0bf2157c03785750dfe14ec3968a2280cf000c0d281a301ba079a030c003034a068c03081e700ce03762fc8116817f000c0d281a31b8a38340ec8e3480c3018401c40678316037c48940618022008c09082ad1dc900e600c802300720024030832b0439018600480190046048409f4039800606940d18039056e0ad201cc003034a068c01c87110e161c1415e830500ce00ac4e9811113d500e600181a5034601846c58dc91c22368c0ed81d9199238dc38683e907ba39247208e4500721c1c7254061800606940d180611af6360c0ec8d890e1a1c1c2fc80dc80c3000c0d180bf1b2a03d4030870d1ba1018607d87070346000c0d28daf00c21ff46e985d30d2a0ba207ac1a30006370408a82bd1ba20a5c07a40bf817e04540d182bd01fa0a6407ac02b01e9045600181a50dfe0c14033890c82231d1c4f140fd8006069470b81d91c7902fe00181a5034602fc07e870d064103f635382990352068c489893b12161d1c15f836101be24b206ec1a90346045c015855f02220afa05fc1a903460fa405f86a70532125425889c3145a27d415f83610e8e03743a285f9146d02fe1f480030e1a17e472180bf09d503d609189be80130e0c00440dd880e037a004c0850dde21d400440b7868612d200fc0a50d160f22001c0b70006069c0d28657070e09ac00c801f05b60372001c0d101ea000c05f40f5834a004400c81a30c7603d41cd839901fa137207ac0b7115209541c380d10b1600440d380190046007c17a802b04d2080c12b80df1292280c4688a0913f214e423280f5029225bc066813317de1f5408a899081eb))) (q (ReplayFast.packedGroup 6 0x135c039812e81cf04e42a883a50742039a0bfc0af00a604e4296814b074a0e8c0bf871d0e460d5410786ef02de21d47a08f450a32153c32385790a1a06943cc87931046059c04b828f036628144c182310156116c4db84591432070c3b6840d1d2906ce0b7854f0a32145c3778f451e820e0c0ae86530c9e06ca147c319122906ce02981390a5a0d541d183a50e3a052c2bc879902ce227442a882d0486094c35381b3057e0a3c00c42df944a10044e342bf8c161a9c04b8053027214b41cf83a50be616e438c843b09c615b424c8413141d0a3e18186fd0d71094e38a85f30ae20062121c1110e2a17cc1218018841f014c057817f06aa1c7409c852d02960e941d083a313aa122c4ef85510af206943cc882302ce025c10782530ad60b7c227864701822334066896c84a7014c09c852d07460e940a5848b13be15442bc8855042215b436a845908b61edc4ec85191e09083e02981390a5a0e8c1d2871d029615442bc885513b613942b68463119905fe09c817f13aa27b44f4848b0f420f444ef89db137a13940f1417f87420e8c377816f10ea3d047a2854f0c8e05fc1298a3f02ba26ec11880d5041d094e3778f45010a04e402983a503b6099c5198a05139e17043d086a71452139412942678dde05bc28b82671e8a3d04329864f00ce15dc00c4267851e1b2a0bfc9711312260c44b86790f6502be09c8749015e0db41b8817f13d221d44c1417f86da0dbc1b8817f12da0b6c4d7417f90ea1bbc0ae8266815f02bc0bf81390e8e1d2417f893503cb09a41c3832b04ca1bb402981390a5a0f443c782bf03c61004271879d106217e43ac81e4857f04e44b489ab1382116c12b417f82721d243a3817e815f04e43a3893d070204e43a48053074a0e840578a331452154427281e3139e137c12c81db0a9227a450c821d13060f9c06086d50bfe075406f88390cd61e0c1e489a4815f0e0415f80af07a204e41638551072a078c4c785c70cd6143c07a816f12d208744de4395827215444cc85c70cd6143c07a816f12ee08744ed42c7944a078c4e342bf87a20ea40578395138e0f4409c8551057e0b1c1f3815d12d226ac10e81ef137a201424b42c780a604e4296839f074a0e8436a86e50dd607540338839058e1cba15fc1390aa2014c1d283a10a1e15240b789c1137a0f2410e8799057e25a21e8c4df04b20d8c36185110a1e189c30e821f01be0ccc35287390ca6019a1cac0af00a628941ca89c50f32137c1e48549141d02be05781388753249c0298347027202bc09c855100a614b40f183950f3221540b383c90ada025c50784590f1e16a4316832b065e1db42d680df0e790e5609c83a5074239f441b81d50daa0f9c0ae8977046226ca0f1c13900a61004089879d1062078a1c0c1390e920e040018934870304e43a3893c857f0afc1f342ff827209a4132832b070e05fc0328a2912ee26cc3c782ff141d05fe0bf8a3e86f320fc7be433b8c9e144a135c6350e6d0796029839f074a044c24f405383ca014c497420f9d7e115a073c133071e3bdc267405380a623e2057c33b1241014e029826b041e02bc1bc40b186d210d407e806f0bfe039a057c1e5036a0d840cc4011815e02c40084379945e13941bc420f84d6083a1bcca35059205fc3a48a3e86c32484245833b89ca249a135c05304d614ac2b588b1029a091a19bc23113610c8647084e511b90bbe4bc84e512ed0ade4fd84e513ed078e1cf83a50a4e126a013c8690766187418e802682730794497405385de078c0f2805302720b2415b8a31091627fa15bc71d0a560c8415b874314650ade1d283a311c2154c23182b70ada26d442a82db0af205344bc43218a561c741d283a10746158c376848b0e862814529843507ce26c432389710aa603540a6804508ad0b2651a848b141504e609c8a3502fe0b2451f417f8dda158c0f28a3b07420e8c529843507ce26ec13386471312154c06a84571d7e05fa164c1e50e9228ea09cc1e502721d1c47341398e8e0d240f28a3101362734132897d06e202141fa89e481570e841d18553089d014e1b4832103ca014c0558a3114221e3c1b040ab876621a41b480650a9a137c0a983370ac6013416e80ab01da1214421405386d2019419081e506760de40298527059228c409c89fe80a70da4032833b07661a9c0f2839f074a12644168ea900a610d4245864713fe154c174405387661a9c1d2839f06d2019419d8499105e215c0da81e514621184029437986420de4519865514210de61b48065076621a42a68337091601343c78a048677283c51289f70273158c09c405380a625e2190c3690a9a07941cf83a50746102419088690766019430586a710760b2419b8a31144a0cec51943618e9228ca19dc49908ce211441943378d6a16cc1cf83a104d210d41c3813501161fb472c8e231cb6253c0f08e52864310240f2839f074a0e8c4348c2b076601bc30582c90d4e0c8424c88330eee105c22d831d14610c86512831d8ca610d2177c1e303ca254c4a882ef12961d1c3a4895d12ae158c52986ed04d2251c1f3832b12861e3c4a682ff88b60a5a177c1e309162542174c3a10746118422742df87420e8c2a98450859307941648a270a5e284a164c5270a52283a163c6a70675078e47c81e5125e078c29389210a56083e615893c83c707944978551074a) (q (ReplayFast.packedGroup 6 0xecc311801d024e00340ff833f0c36078613b87b2820b0c840708a55088606c40c7825f08ee063c02e83b30d7e153444b87ff02a60d74082883f0c7e3df4301827f1e820ef2082c89702421bac6ad827f073609343f68d631a9e07846b6401d803a0414170405d80ba11945da41b18362082c0c841b1864a15840d8825f0a7e11d427d8574868311d4123c85d07ce03d438086271081082e19281b104be062c434861d0c4e213410541b1864a08440d8420b86d2080c06f83a7153a2ac456186470b3506c65848af7064a097c52a824706820ea429f839505ea1f940d8820b150e2b4c570847f1561082e191836d16462da43c485ab04150ea657b83a90886104458c813916250ea629f82fd150e2b0c01b8ab08683097c192836904062bdc192818b158604e454e4247864a097c52a8ba307520f0c5a880cd0abe080c451834106d2191c1238b26878729545d38ba3064a097c0c58b270a6e028429f87e5171608ac3cf87770882182c30a873506ce2db21d4cb7d07522e9c5d1813916a10ea65be8ba3174e0c9412f853f036a0bf4593803716d90e9632b851314a6143c0ae86eb0dca0a3c0338576874719ac06f43a181420e063788788851f037c35e41b1868e0d0c58f41af835e06c414743718cd603041b883e682bf0e541c3836902a61ffc1c083b310d21ad435f883f013a057c7a0805b039e0e7e28f80ec87030da41d985a901fa1ad41c043958cd604843348381813a1bac35e43718dca02721b0c3690ffe1a0a057c481015d082e051861504150cde3248f3882171a7c08581b8864b06640cd8321836a097a17fc553019e19242ca42ef8236037a0b3c34d02cd0bb627a8f2685d31bec118429788d60792147c28f052d0b7e28584a28477071411f823b0c8e1b5413f42c98e8600b212fc25f16150afe3be877f0f721e0c18f816c84bf05fc52a825f057e084457b42bf86920afc54e82f515c20b1e1b8841f09990b0e188838c857f1d1458486f903162b0c54382a7819e117c050820e845f054c1b280b50fae0cfc153822e856f0fb406785e880a7014c1e5429780a615f2147c053078509be76d80ff88ea03fa12fc17f14aa2bb412f826f0df22c240c68a9d031e2a1c1478ab1013e0fb43cf8773084d0a3e0c68a9d031e2a1c1ac81c304da07d4078869906162b4c57082810a622bfc30f809710f6089c31b813d095909be12f817f0df22bdc576817f14aa2c24308818f150e028429a84411006207a12fcaed02fe084452a8ac3031e2a1c57b825f06aa0ddc393425f831a2a7212bc0a103c906ce13981b2848f156c1d540ab86b202aa111c2730ec908760f783d6842314f423780ff89f603fa107ce790449079606580f30efa1dfc73e875b0a0210c20d1c3b909f2068a0bfcb0702fe2c2c3a38aec83c70dbc0f783d305d905fe0bf8b06834b0a0411a417f834a2c2c0f182db02fd03c613680f083c72c2c0d28a5503122b0c543835502fe062454380c10c8e15943db86eb1dfe154c19a80cf15620eac13980dd1e022bda0eac76b01de1b340e741d384e600920d2c199160e06940bf8b0a834b064c1ad8a55034a09c45858a9d0cae074c57087790ae62ac43d3875b088a2bdc23885c283a709c434c41a58326295454e81a504e62b0c5588433019607bc3d584970f9a191c0d38f4115c106ce3188f00834b0d6c52a8ac301960dfc34c80e115c22284330417f8e862c220a2c54d091904e62ad864901aa08c475f8594823303d40c940f1863616ea073c5df1efa0962028c1f5070e195c137815d1d26014435085e701ba0512057c1190d0102ae139869880e7179403940838c4e1932029c0af0156014c245826901ce0dac1c381d504ae26c2029c13901561d0c057805303a60dfc0bf82c90f4228940d282c709be096418d86c30cce143c2a480830b6e284433582bd08ce266c08780a501e1069605780ab02721d0c0bf81a512f2014c296814b0ad6091c470417f815e02ac09c874303a60694029852d029605fc2b581b30f420bbc12383208367014c09c852d0296262412388f282ff04e423081d302fe014c09c852d036615b436a885504fe3aa432382e883a7074c0d2c17f00a604e4296839f07460f9c36a81a513f6282c0ea81b3056e15140bc800705fa182c4f889930ff6105a0eac461027106961f386d502fe249c0d2893c8367014c09c852d074a0e8440881d4834b014c09c852d074a0e8403187a106c207543b088590ada11b423388d882ff154c09c40e7891609944b840ab8272154c49a817f058602bc0d981a501560c9438e80af096e122c164800303ca27da055c0af02fe24d416181b3034a1c743a588ab10ee04e407380ab12e226243d083d105de25dc0f1896881cf014c4fd820f146a1e9c3d083d10f060b7a055c1390afe08741c780e70ad61eac14b87630b9602aa0d2c053027214b40a583a5074614343c982110bf20692108c48b04d225c41c38336834b014c0a581390a5a069441183a3074a14343c985790f32083c1c788bb08c6088c43080ab12ea258c323825e841f25e42b988e08367014c09c852d02960e841d1826507ce030416d80f50dd6191c03885f700e606cc0d28823041e113c23188e0841f014c0a581390a5a069441180c10c8e0f9c36a82110ad602aa0d9c39f074231bc63d85bd188a077461440739d5e) (ReplayFast.packedGroup 6 0x1ca40668a428277184429a82250f3e1ddc09d8441148d04ee0ec813a8507291c547861f155107ae0f580a3014229e2103c1c5155107ae52180a5148d072e0e581eb03f7063454c41eb82ee294477d81fb05ea122c3238abf15ba2bdc06582068397063c0e58283039629640f28a8b03421e6473e817703d50a0e0c68aa083d707ec1188ac6839707940c781cb05060bb423583310daa3bec3238611071606343948a910342028417a87990f3e2a543e387570ee621fc1b981c501ee19cc11e81eb05ad0bb60c68a44850706340fd41cb85da3bec1bf864705060b1c0e580cb05ea122c53f825f040f081c1c742c794f6068417a848b0f322aec0df8ac285070cc436a8efb0c8e05dc524837705ea122c1638a4d1e1e1eac3d481c50f9a1f7c141823c85db05dc0fd42c785ea122c526838f14a907ee0c781c304da00a40fa837b06b23bec19881190cb2196c17586a1003208b427a82ed03f507965888afd14b6063c546853703ca2adc1e98c2f06a20f743cc8323031a39f42668aa283cb2bf452d818f151a11ac1bf81e51592072c15fc18d1545072e06580a1057e072a0f2c35914b63bec323833115fa070c13681f5031a00a41758aa3068e2b9a01ccef503ca0b1c5748af10a6a18445278039152e062c54081a101421dea01cca4f08d60bd456d80391152191c1a3c3ff0ae6156c066881a858f1d141638aa103162a2c57d8a590f121e7c3bb87730f2202841328b0901820d1c26d8ac6868f062c5458afb0142052c29a8f3b07fe155c1e1841908f211ec1d78b030a7613dc01784aa858f0bd45728349058e29620f2cef515e6079455182f503162a341a38ae706da2bf452d84058f121e0c3f982c2803b032c00e41e595e63bd45888afd14b604e43c0855b019a2b243d588a90ec6079202ac0a30c3d00e609c8abc801b21a431387e90a9a0cec1b48153070600e402a800c862b17cc00c40d99052036201cc33b007204de2c1813685830c5437786991e8200c430382c0826f194c09b43718676171c2f5866b0746143c20241ff9cfe07e61a2836f0719055e06083e70bbe15941ae837d02aa21d410f83a306e23df40fc876b0c9a1b4407740878fbe021a04ac5670011020e35f808281230d64111400d826e194c0ab809500ce3b64048800d03fd101e08884f90e2506f622d81bc87bf1b241ef4055867601543138734880b1ad439c865300310b0602c865d0bc60b02028c05102310d7e434854d0b8216cc019806e843f0d7c36182590cd6189410f43fd9a4e0b3a093cf3109da049a1fdc7a117290fd61a2834316c5044e0898d7a87df0e1413443e9956a0f2454543e589061b2a1f0cee10d3103661b981c501b10836234855304190f761e480a511090f662aa86dc87af05dc07c43d38c22185455b43cb819e1d3a1b2ca85160600dc55740b586ca02d21e1c71d08490ea62a883a8856718ac159415f874a057a019c58d00650b2632f82c880b7086c02d43a98a4e103a19ec3510829089e296856c8097118c025403986c600e4399420d8ada083402b41c1954a0f2453d40578146136a004c0090335012e22d8a6c808f0704025804701d900a601480570679075644881d4827b0f0c00040b58fae02d409e406b83ea01ac0fa83a9044d0a861ac82a10739077669c8d5f03ba352a1e1ce0f03ba391a16bc32705ad065613681f506b2065202bc60b00ad0b862878f6083ab1b8421e82bc8017062400580ec832b21ec0ea822880870fcc02183fa82930b840ca81488087010c3074227887a089a103c1c5040d0efe295852915f90ef62aa874d08650b860ca8cbc8437122c170413d844e08b409e40db8436036c09343a980d61382116c22d0b6e089a1d3caa10e862a8a166c33b0246006432982cc846b0c4411a4325838a033c11f432190561e140b8415987fe03340ac42f787fe03540ac42e18ace0b7613281988017002c75b40b386be02ca15ac6c70be61c6a159c1b70bea0efa135c1b70d8e17dc1f2420b8aa60ffc22d845083cb191c33741d5808e3caa0b5c62f02f1051e1b386bf04d504660fa84c4818b05ac06241058fda0f82073c45b14a103160db86930e8100d62028034801b003409380ec817f11b45c9405d8a4e14a45aa405b84be016c2b380170cd6046202dc567002e064c43a81b106fe097c1ae815506e215941f380c11dfe0e8c073860703a9007600d84fd03c9005e00b81b1031e29542318b06802f097c0d8805d0a9a1234268801700b6051c1d9854d112e0d7404c80c504e21e843d9894f0e1a0b7400e405b864206c400b8097031e29545838a9d02d22b0a02ac0bf02b9005e12f81b100ba0ecc076835d002e026415982710a9a12342ea84d100aa1e843d9894f0e1a00fc00ec2b510ca0fe200bc25f01da007412f81b100ba0ecc2a6848d0baa1e843ff806f0f6600fc2f7800b1d960ad2005c0170016049a019c0df0ca609fa00ec25f03620d740a9805d0a9a225c30e848d0726007426880330d0a0e6c1d980550c4e0c843d087ff024e00fc00683b103fe0cfc02d80bf060a29ac1fb405d8362063c52a805d04be06c40c7820b020a03b412f81b10a9a225c1908a5502be10ac22182f68417097c08280ed0362153444b822102be09da082c10504be057e2a6815e820b06c41bf810504be15340a981b106ba1e843ff88970376)))) (q (q (ReplayFast.packedGroup 6 0xe400e800d109a019402b8ac91522292417a818b06922aec53d836d0809015e032884d00ae0d2403780810692062c1b782f504ca0f9c06081b10daa191c0678557009a19bc1d58327104a29fc3ef8234810301bc1b7855f05ea03840678a9505f2117c18881c5071a352c6a787f10cfe0aac0b9406f86de291417a83e70182293436a8647062207141c687f10f8e1d5c26c406582ee09ba02fc0cf041d015e52d8aa303160e8454640518c8e09f2013c31115cd003601c801d0df200e400e805115d22ab455f8a5106de07bc0068027153203040c58647056e2a0a013c71d068a07bc0a680cb004e1fc40fc82f515ba03941184027850a1ee41c18adc801b2ba457e806f15fa06d4006802715322b7400b80b70fca2b3a028c0510a6a015c5528a490c32028c020877b0381015e028805715561724527405780a2010402b8619003e1724521405180be2aac55e8a4f00822a0402883c880bf017c564806500df0d040c84065836a00340138a911576005c05b87e51571017e1b7826f0182191c0c5847500ae07bc13281b1048e013452d405783d6291c1c08a7880a339dc02b404d87fe033c22f85570fa101062a080fe804f009c0494039803a2be4020803904e601341bd81f500be2c3c29a8a5700a206240558a89034202843cf87770882182c43d81950a39014600e804100720134139802906b2014202fc1f506f609cc1ac848d0c5e17ac28a82a1049101360208af9158a0134587805f14ae06241538a8880bf010400e803901562b8c562827306fe122c18481431142040a026cac50082007401c827306b205142478a890bd62c04353804d06fa0e7452b830b01362b5414f828101562b8a026ca9f009a21ac56a404d891e2c040a28a890596100201cc0b1003a010401c8ab315f20134587805f14ae062454481d90791017e5598b0f0c3209c454f8a5701460f8457181ad041219b43de404d8072010400e835d01320a4c1388ab315f2197c3d086990db62b8c0d6806500de153443483b3009a295c2f7894f0c161c0c0518dcb1b921f046e9805f1b8501963d08b011512065c089403981622acc56281ef00722a7c020834b15f206b40328189151100e65598ac500822be400e80b106ee05340f7834b00722c3c38e808115c60a040428488810300e458785350e3a020201cc03915c61e84580848b06be2c1c0e88a88810b1f0c10e8a5680cb02943c583c8808301042ed801c80832bbc57c801d158a01945878349008221d457180b104ca2c1c2ab80c10c8e0dbc1868a570f4a1d741c6404195de2b14042804101632b5404d8a5680830d2452b8ae3061a2a7c1b78040810b2a7c29a871d158a02060a68f41010a1bbc0b786530c9e2c1c2a783ff04621e9c273847b0bf2101c580406595de2be400e806504ce2b8c058836f036a0f44544847f15a9019600e8aef153e0194571808101632acc43587e902d617ac56a8a89095e2c02040c3d115aa08c418681fe80cb099c00e4039801a2a2416583c8805714dc30a80a50055007609d803900460072015c3c901021e7a00ec0390056007457d8af1156a1f9417a8ad715ca0db4186806505f62a2a032c2f515ca1f9456b818b10d22a8441f80b1016e2c2200ec0f700ca2ba455e8aab006e18545408369036a047454b836b149e11ac051801c80cb03dc0838aad157e1f9456782f515ba0c340fc87f10fe639f43c181391506100457a806502f20de4148413985ea2b740c58869153220fc058838f15ed041e07b87e5020e2a94553836f068604e453c82f515520c341c687f30f060594200810f06ca0194360817909ee12c414883db10b904e60c58138820f03dc30a810704f207ac05e8d03032220fc7be80c0820f14fc0a98c2b076621a435a883f027e157c05885230372041c1cf413982722a3a07bc0f715d22aac30a8a4f014605640df8a8081ef1f9407b8aad159e0fd4528815f1506027c17a8387042e2b7479d86d506da0c340468191071a04b43fb8e8d025d03de3f2815903d603dc53c8a47154e051c20882f5070e085c3cc80c315520a0c36a87570f2a04ba07bc1eb0fca185417a88a908ba191c07b81c70a6e0f243cf87770839071e53e840314fd03de22e861503d61fcc3fb87830f7e1dcc43f83c9041219cc52181e901ed06fe29b877b079105661b48202828f14dc259408187fe11743f1402b807205640158af1158e0dbc3f288510d822b5c581831306860e343f9878308022a2c0c58aa114b20d9c29f87350c4a051c57d855f01be3cec17b402b82b200e43f288510d8202043538af515d22afc56781bf1506062c54c87e5159e0d0c1b7802b05d22b720dfc6ab05ea2b720acc03906ce080a040c03906ce080c13d803906ce14fc39a86250e6616cc17e811d040600ac2af87e50242037c04087390bc617840ac8139148a2a5479a80cf1aae35846a58d59129e071c2e68d5c82b32924548846b02b100e601c813b805a295a01cc03903ca072c09d8aad031e0bd42458a8315ba2bdc52883ed031a1e640df8a98827700e40e5864103ca04ec55a8a59031e0fa40ecc79f0eee111209dc611031e07ac0c68535071604ec12b81d90e520a5c52141d9806e076212bc18f031a29241638a9083b3291c5478aa508d6095a09dcefb0c22063c0f580bd0716340c12a824f0736339467e8d0b0276) (q (ReplayFast.packedGroup 6 0x14ac09184e515be03945574123807639f442a87a90fbe1eac3e685510ada048c2318a4c824704cc11d411384c2048a07fca9515462a3c1b9871d038a07bc1a980e51a9a2fcc695824b0f9103de00480c5009a007c2b38251074e00dc1bf80250636064c07b86c90926047c15e821904ed03de25b80f709ca03fa07bc03b1cfa21542a880f70a561a742b640f7960a296c07b81128247296c582804f0227149c1de40ff84c21d0c581402980521d3a07bcb1108da296a027c46314b500ee1c78433149900de1ab84490075009e013804e803f016c00f821b009a0314004825f09a22bdc07b8a9c803f016c0628009009a086c00f803701ef2ac41e78a54806f086c12f844b15ed007e1ab8b5d002e295412f8b1300b62cdc01b801f0f962d5a071c2a916210066071801881cb07bc43c40dd8a56149c5ad40d786ea04cc0be403b807605bc09482c10a360ac2062cab90012013418d8a910aaa0314563837f0916112456180e11576050c4508133149200a42318d2b1a5e077c1ea40c58e862b2426f87a10916076c2878ac101ca2b0c55d87b708f60dd409982c4809b00240c240398a56149c5c2400980722ae401c8009158e1d0c0268ac8817f209c43040098072002455c818914f60f4456480f7018a2a9414a8abe801300e40048abc80bf14b402f40b38d46073a053c469017d00e601c8a4b014e00e40048567159a03041f385df0aca05bc77f889b159607140598ad702ae0b2456c40b386b2088c13980dd06e21c0c70b88071c29029e01c8a4b001200e40538aa7066a29f2053c189159902860f380a704b5021e03987550949017e23687d480972a2c3a18a8c807300e4025405986e6021a01cc5650712159c24581890f6e030401286470b4e09640bf8551007203dc02c85fd0222159c02f82c9151a2bf405083210f49017e5458afb0142017a02cc0c10aca1edc01c80f700b218142c286eb071205543c38339031200942d382590c8e05bc038848b016603fc088869d0ace09640bf831b02261b242a1809704720af408780d7029215a402f82c9151a058c73b817080bf2a2c02f8b10822715442b382e5020615b442a87c702260b241928ae682270c9457240ff8f2e0eda01cc5650f6e03041c480250b4e09640c48113024600e452880ff14b200dc52340398ace04ac164803915f504ae55b83351519048e0c48389004a122c2b287b700e60c6c1ab80f5056a0eb44ee86c703aa13e408ec3f705ce0ae409582891e3d044e1c48025018a09da088ca590e86296a083ca710e8629ca081c56709ca09841648b02818b0e2401280c1091615943db80730dd63bfc18d80f50c9e0eb44ee86c703aa0452043c1ef0aa6033c2318f390fa21f3c27f878d0211012e004804b009a013e579874315e1012e43a8adb04ca0f9c039887500e203d436385f30ace0f440bf80c1009e168432f81c51c2e383470983c70bda21bc456874b0e4a385431485b70cee012c09e404f87ce21d403880f50d8e17cc2b3819b04ca021c13a85a5036e013c062870902060a2c3d783b68207159c15983cc818b1b1c06286b281ff298c3a18a6481fb13541108f0481ef0df40e940e595821394561404d86c60e24361821f0e6203040c38378804f1d243a38b10803f07bc19e40098e921d1c0048ad7158e2c441b186c304b20ecc1c48187043e182c5458afb003e2ad2004c38b0ace00242b38a5b15b22b24132836f02fe030443a85510c8e039457e87a5009a20ac18f8767004e0e32072ca5b0182191c07a887501ca09ac55b40e5819e009c0f140b183023a52052c6ef1e821c5432786530221024e14081c5071e04cc13140878cf20302007c00f0c8902162a4862d0e5e1ad43c7832b0b520cec06f85fb0031020630e862700ce048c1f2406591023ce2028c3870b52014407e832d00ca02742eb801880cb1ad476240518b1a196c147404786d21534438804680830e1c1ca850f11461cf432c83a28073172455a4029819e033454840238b922aba00ec65702ba1bac31c400d803a00e400680230df2010455f818d15322944065827300520ddc1ac8efb0662024432386d5061608c43d587a90f9a1f7c0288add06360694567405185d607b41204041831a2134020808114ee0bb454883551df6122c067864700ca097a020c18f015609cc426804100a202140d087991cfa0294210848b04bd0216055818d1492293411883310122122c3d486d506163c3c0434081909a0afa028ca7b010a3bec1ff855b00a101062ad8a5b151a2b2421880cb0f4e1eac3c187cd02da08ac18f8ad90ade069c5734023801a00e400e86f900820bd40114041955a2afc0f78efb0c8e125c0fd40238102063c01181eb06fe024c02082250f3239f411880a5957615cc524409394f229ec52185c91519021622f8a4281030e2c0c68729151e2a44011835103de2a8c30c83dc80832adc1cb8a5b15922adc0658244801b00e400e86f900720074006804115d22afc52880cf01022a644268afd06922afc1f382f50daa2b7402bc1730fe2015a040cabf109a2bf41a4836f0f0239f43f8838d05ea0c4456e406f8be618ac348405786de0b0a020c039003a00344268057157a2bcc0208a97157a293c067818b01820994540864703620d54032c55707550106527884d15e60ddc26687a70f0606840208a8080af) (ReplayFast.packedGroup 6 0xf9c36a82db00f62a9455d88610f3e1e743e1875f00a901ee19a8aa9040e033c3ec813a80ef013c00d82db10ea03d41f386d50312132403b835904e60244315830b1492290c1a6814b14b6293438e828106e606943ee80798f06121c194816680ef006c02781891486006c16d887502960d3452d8a4d1492047c5234055813e0fac07387251591008e06c813a8037013c2b3801b06be064a00dc02301f6013c00d85530ace219c7a083190dde193c121805507c219f438c839909c6022452881071491015600d8a448047159c0c9802302ba1b54027848b04be006c1ad8099061629143fa8a4c8047013c245801b148a292412f8093149900760678660803703e4027835b06fe00cc0118547010e006c0ae865714a609c404c86e50e0e049428b801d0e120ff200dc04f09160d6c01180870286154c12f837f00aa228400d8077152203840148abb061e04cc696839b1a5d01de03b84630dae01ec0d1407781c200a45518a95151e0d3c0e28bf3023d006e2a9825f00ee00a403c8aa5157e2a4455d80a306ea006a03cc0790289021e7a083190d3219f4052407981262b7455485c915cd015602780e10916154c12f837f04e602ac45081b300ee00e40148055157e2a4455d83ff026601e416c4055827a024c56e80d515cd00e6070807701d600a42b688551cfa047409e8a908047013c245855304be0dfc1ad80330046075c0ae865710ce09c404c86d50dca1c1c092803700c2116410a80390ada139402a82d915bd00e642a88571cfa1d6c01c838f15ba2aa42228ae680732a645518445151d008e027848b04be0d6c06b80230072139456040398072013c245855304be021c044810910aa39f408e8a90810f01dc55f8ac9154a15b415284448047035c027848b0aa6097c1ad80230a96022404384e5027e0152043c463010d02261bf80331e8205bc18c86ef0d32193c33f86790cfa145c12980890eda0f1437e82e305aa0452043c0dd010e0ef206ec0dd0ada215c42d882f0ee62a6c23d8171012e05d4087849d0d5a2a8a011c25f00ee08540148145077a0984272802315e905165518a99033a2a3a06bc04f0916097c1bf8273015622840d98077042a05145608abb01ae2a420a2c0e104be01dc10a8029027a0ef4272813f81262b7a09ec6611529035e27280d6809f0254027408d89ca0832027c567030a099416d80f510ea0f9c06083890336097c36a8647009e293c12f8af3069e1c742c38abd15b6033c1b98463050202345748629027e2aac11781ed027904fe06781ef027b0b7c282408d8aa21e9441287df0275013e3a38a5b068615440278ae715920db418680cf071a02343f881a909821da209dc30f034903560a682310f561e4c3b180d481ef05840f94081863a09a4199832b01ee020422682cc82730d3c08f4137803e2b5a095cafb16220a5455a40e3874e2adc0718ac882533d043238875074e2b1c2cd8ab482472b5c3a18ad8821b1ab4086411f835a07bc38e837305020c3c445872509790436272843681ab154406a810c81270c3c049411380c2044a08ec38f04622aea049c377012500de433803703fa007208dc67b0e0e09fa089c68d0d22193c18a4079897e01e2039c07307cd022604483030da601842dc82e0821b0f0c25c820a820f14a40de406f80de03d2081c55b04f903fe2fe800c80ef01dc00640fb8b1a04da07bc6e707c903ae1df800c8067160c01940b3821a02ca074c2d101d6221c79f80e881cf0d2c0d680e681e30eec21640e7861e0a7201bc6570ca200dc2d7828e81cb33b414c8d18817f00bc060403b8b1e0fc201bc6570d19007e149801f006e00ec078818480ab2a6c2728a9c806f015401b40878a56149c58240558526007c2b3803b0dbe066201bc087004e021c05f8641043600ec2b3805515f62a8455a8b11161218642fe803702862b9423b81331b55015604380bf00760e9c3a18037156e2bf452d805515cd02fe01d856703320a4c00f803b010e02fc1d3837b04d2005c01b869d01ca14ac3a18a5915ca0dd409985c502fa025c249810281cb1a7401d83a714b62b9c1ba813307c6040c582852702f902fe01d80f8810f00ec2b3825080271d245748aab00262a0201dc293003e0b6c149801f007603c41c2821f004d00ee01d8293003e0b6c3678385004e0c6c0608667013a13e408d404d817e089a01dc293003e01342b3819b0526007c01d838506ae0c6c1ce8255018100ee149801f01ca00ec026c7ff0312039a01dc5670336086c1c281550ace1b7c1ab831b009a15943db8eff025e00ec060865908ee037c2fb80870db2047438d40e581ca0a4c00f80f70312053a07bc293003e159c42785670336112c1728293003e0e140aa85670636013407b825f0aa215943db8eff025e00ec06086590cb61b5406f85f7010e04b436c871b09c6045422c856d10aa20dc157810716060b2458240f785260fbc00f40e58526007c1c2802501ca1ffc073c2db004d0396149801f070a00942f840878d8e0274060404d862e0a1c12e819b06ae0e7478c80fb010e013205ac1f50169021e15d842e80ef118c073404d850e0d5c763840a807701dc043401f809a0024062801f063612dc2b3837f006e00940a1825101ee074c07083cb1142064c07f803b0d92124c08f82bd09d20f7a01dc03b0f561f341bb84b70226))) (q (q (ReplayFast.packedGroup 6 0x5c02d80290cd606ec3d08177003600042b38041018a0384231847701960f5c2a68869024219a4375827f1ab604d41268671008e01640054017802e00a40bb856702be064a00bc02907ae0ecc35380310002031421987ab0f9a006c06583770f42122c00b846302d2025c076810f07520fec19b8b648053006c0008122803700ac00f835f00420004549801b00022a9c01481d7018900a6000801b0916097c5538273015600842a9837f046606cc4508ad900720354567401b80420004549803100560d6c1bf8001091600cc12f8029018a057432b827110ce00dc04c86e50c72116408d82cf024a18a456c80eb00362b3a014c03100020f3c567802f0c8e3be413f86e500660184014816908b221ca014c5190a1e025c01440318002292a015c02101f100a603084388043000416d80088037028c30c871d0aa211140c180cd102a1d6c73e885702f612ec2b640158aa200a2008c5f908e2068c1dc84f9015e0fcc03680111e0a00d411b40139e7e1f6c0ba400f8caa13440cd40058082057c0288012800300140008094800b0004002802680030054060864707ce159477f887503120554245837f000a0a4c2b3800106b2055c088801b059200842b286d505262b9c5648373038a04ec3f087cd001e08f200dc005002a062443a800102ae0d64060864707ce159477f815509160dfc1498b110e3a0d3c00d8021838609b40fa8119013a01cc169870700d608b405981cf0d52108c1fc401b8daa0a4c5638a8b15ca071409d814b0fc2198c3e6800f83da08fc06180ee800300542b28eff0182062400282930ace006c04e800f06ba1e8403186bf015202f407f84770db6000407281eb035a2ab2007c0150182159477f801b013a21d40c4848b000a0a4c2b3825f0aa2044401082c908da2a3455b805f005601340618afd09c6098409780bf0782003c2584021800a00540c4848b04be2c4408885510182159477f801b013a17dc149869d15162ad4086812b013e013458184e3017e0f0438d84b10ba203a43dd82128037005443a837f000a0a4c00d835d004100a6272804c804303041f3856502aa130c30380ef0d9a00ea00dc0150182191c43a8189000a159c088801b05922b9c564804b00922ada00dcae5158e012c0248ab4802b122c07c8017009e00142b38015003611b401081430062057c2a68869037619ac33480e10c4a11dc06f827f026a00a4023cd711a62131c6b54031891603e40108143009e159c00d82c908da005400b837f000a00c40e1826d016a11dc5738aa302663682018c005114203841d380cd15ce04cc69581c51591008600d8015091603e400b804f000a0c647a086ef0386191c2c780210ace0b241d380cd08da08042a8815b12722b241ec8697020610cc36b816915fa0c9c0f884ff0a0e1e9c3d5807d00fe1f5c05683bd0ec6043c3ba845500a613040a8401b802a122c07c8017009e00142b3801b02862b94018815f0376073407085fd08ee01a45504031800a03e400d8ae50916050c00a8017009e0dfc01881c304da0c2c05a85fd154203ac57d837502661fd40be84bf0d5d00c600288a1039a038455081331a560714563401b802a122c07c8017009e159c18c8f4102de1bbc1f081c30a1e146400d4021876621a404580588037001455080050c8e159c563869d02d20f6400d809715f6138c27287191606041407e401581f2001414980150062057c1d9804701c20dfc13b88a100421c3401481dc8063005424580f9002e013c002856700620b241d3835b15ce0a041c787a70fa62adc18781ad05b2187c1a5829b0daa025c08786e30f6d00c60028aa1000a005407c8ae50502122c00b804f071e1eac73e876310aa00c418582f10daa09fc323855116221a74295856d019a04c2018c005162214ac1c78e7d10aa1e9c3e98551000a2ad434e856d01ce0b64271808e805f10cc065837700c9005607c8005002a057c0f040158ace03e41f0816f0a1e0d6c3778f410632122c00b8551009e0dfc0028293002a11b416480e3049e0c1409683b1005e049c0ba809700aa0e9a00acf41000a1bbc18c80b10ace03e41f0816f0a32143c1ad848b002e15440a9804f06fe0a4c0948031049e0cfc08b8305051a04b41d88141002a00bc0938175012e02ec037845901e101be5508055819a03cc3b7817a805f13e432c802f05de1c5a027c0f900aa013c3a18a5b02be15340dd81210dd609fc3238a4514a20f64524405989160dfc3d9831906020884182828d01da0ec41b04055809e1d0c07c805502be296a02ac04f148a291c1548a48809f001452c404986e60a041a6814b10c2027c0f787990f3e1b143e387c30a121c7c3908f39047a081406180c70192067c0e4812f035e04b4080403d8c92016200dc01b09fe040c563401b877a2b1a002c04f003603d4041804f0916097c00d82db10ea01c407a85f30182191c1f386d5031201dc02a835904e60244315806f06160b4c3818005007a29fc53d813b038a033c3ec403d8a5a01e455d8ac9050200f403d8ac0800b08a400285bf03ee012421480b880f70d3414981ab05461bdc07b4079869a14b4139835900f60dcc140834d029604ec0e287dd187601e203dc551019e0eac0d98adc80ab013c00d88750182191c1f386d505b6062402a8a7914fe008c53d405580ee006c43a80c10c8e) (ReplayFast.packedGroup 5 0x1c00781d70065003e00c80270002003c1bf83830056008405b8040801f00b400b800301c206640558011114200740104007801a084400382db0065001e003800d002a00b400b80cf002606cc00680070376006c0058029069e0f9c36a88750042015c0154007801a008c017800f00a2001c00f400f804600bc0068ab700762ad40c687451555001e1c48217018214f42b2815500320144007800709861b344478cf880470034108802280770e2410b86eb0dca1be4239818d04ea044a011c00b005200cc43a80c105b600841f38647005a1b54011401f8ac205542a4800f01820f9c00384c3025e00ec67c4013802a00ca008c03d00820d3c01a800d04e6007c0c4854b06b600440ba8393012e00bc00081ef035a032c10287b90f790046139801f06b60104149800d0a96004c0c4803504e20004065839b0bf2004401f80db01a5007e00f804104e606b4017401f807a0104139801f069e00d4017809f114a16ac1f64041801600a201ec00d09a2006a004c375001100ee269810a8033005400c4039801e000a01bc021061a00a200cc48b05b9003e007862d0019003e434800f001a134400c868908e6066a00cc5ef0be6003c1c8878f0d6a0cbc00c400f8e46197c007803d0c5a00ec29f80390aea158403a86c10d6a00dc033403d8a7e0ed4434803b055a00e601c86750e16210201cc0390722003201cc039007a19e41da884d04e900f601d86b50d7e1c3c42687e505e61644050403b8e46197c0078473001900e635f80d0801f00e400d800f001900e60018a58806f17e423a85e10bbe010c3954035805a09c4019c003002d002e005801680630ddc0658065084100060008a9e805f0004559402d80022b12015c00115dd00a60008ad4804f0004583402180022b8a00fc0011511006e0008b0e802f000452b400d8002003200ac00104220032005c001013500260a6834f0e3a0a0418385a2800b0dbc2d88420800700b4000c0050e92000c0008136800b007c00a8003002e002c0008b8f1686001400440158006002c013400380360e94000801b018a0f4400080170042006c014800b06e2000c0428081166a2d1c00a8b45011a06c2014c3d114cd006e00d87470042005c000801f169d006e0058021002e000400f8b42802f05dc0058184802b14a42938b908017007c000801b0062005401481bb014e086c00585670f4201040ab805d018a03842a98477169a2d1c5a48b45019e0ffc17f847b17f62ff4022401580521e8401880010916005c0af8463154e2b44569801514f9005e24580290f4200c4005801b000200240628b4d168e2cd45a484e503c200f45a0400b8062)) (q (ReplayFast.packedGroup 2 0xbc004802d002e00e400d8353000600ac00580050062201401b4003800200b400b80390036000c0a6837f002200941f0802902720082004c00d00a2006c1c382330032009c0008017002600d40018533004a0f8432b80290042033431c81ed0011004e00c8027000200ac0058029016e00844338032801f) (ReplayFast.packedGroup 0 0x15000e00640008027001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25293 : (runProg 6 (evenMask 217) (s25293,get4 s25293 0) p25293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h80 h84 h100 h103 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6150,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2713 113),Z7548,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3830,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u29 Z1255 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6606,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2878⟩,⟨⟨Z429,(R (R Z4056 u12 12) u76 76),Z429,Z429⟩,⟨Z1408,(R (R Z5037 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z6971 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3081 124)⟩,⟨⟨(R u80 Z755 80),Z4238,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z7211,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z4649,Z1137,Z1137⟩,⟨Z1956,Z6358,Z1956,Z1956⟩,⟨Z2764,Z7585,Z2764,Z2764⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨Z1335,(R (R Z4933 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2166,Z6737,Z2166,Z2166⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z506 u76 76),(R (R Z4095 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1473 29),Z5122,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z7022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4351,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z7335 u24 24),Z2522,Z2522⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),Z4716,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1981 39),Z6410,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2784,(R Z7645 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R Z299 u72 72),(R Z3992 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1359,(R (R Z4972 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2198,Z6813,Z2198,Z2198⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z560 u76 76),Z4122,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,Z5235,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z7087,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z934,Z4435,Z934,Z934⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨Z2575,(R Z7501 u24 24),Z2575,Z2575⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1195,(R Z4761 u72 72),Z1195,Z1195⟩,⟨(R u39 Z2038 39),Z6494,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2841,Z7761,Z2841,Z2841⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4027 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,(R (R Z4996 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2240,Z6887,Z2240,Z2240⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R Z692 u16 16),Z4194,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R Z7116 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3333⟩,⟨⟨(R u20 Z998 20),Z4492,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1856 100),Z6062,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2613 113),Z7523,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),Z4546,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R Z6186 u24 24),Z1924,Z1924⟩,⟨(R Z2731 u125 125),Z7559,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6638,Z2136,Z2136⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z4068 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z5043 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z6986,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u80 Z806 80),Z4247,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5593,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2509 113),(R Z7227 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3403⟩⟩,⟨⟨⟨Z35,Z3686,Z35,Z35⟩,⟨Z1143,Z4659,Z1143,Z1143⟩,⟨Z1963,Z6367,Z1963,Z1963⟩,⟨Z2772,Z7609,Z2772,Z2772⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z1343,(R (R Z4954 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2182,Z6793,Z2182,Z2182⟩,Z2952⟩,⟨⟨Z510,(R (R Z4100 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1483 29),Z5143,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z7054,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7341 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1178,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1178,Z1178⟩,⟨(R u39 Z1987 39),Z6426,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2797 39),(R Z7670 u24 24),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z306,(R Z4000 u72 72),Z306,Z306⟩,⟨Z1368,(R (R Z4977 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2210,(R Z6822 u24 24),Z2210,Z2210⟩,(R u124 Z2988 124)⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,⟨(R u29 Z1504 29),Z5241,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z7093,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z954,Z4449,Z954,Z954⟩,⟨(R Z1789 u36 36),Z5994,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2579 49),(R Z7505 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,(R Z4831 u72 72),Z1199,Z1199⟩,⟨Z2045,Z6510,Z2045,Z2045⟩,⟨(R u64 Z2848 64),Z7805,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z357,(R Z4032 u72 72),Z357,Z357⟩,⟨Z1392,(R (R Z5003 u12 12) u76 76),Z1392,Z1392⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z6905 u24 24),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,(R u124 Z3029 124)⟩,⟨⟨Z696,Z4203,Z696,Z696⟩,⟨(R u93 Z1536 93),Z5448,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2447 64),Z7129,(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3341⟩,⟨⟨(R u20 Z1005 20),Z4499,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1860 100),Z6082,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2617 113),Z7533,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,Z4599,Z1124,Z1124⟩,⟨Z1937,Z6218,Z1937,Z1937⟩,⟨Z2748,(R Z7571 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z4923 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2150,Z6674,Z2150,Z2150⟩,(R Z2892 u128 128)⟩,⟨⟨Z465,(R (R Z4076 u12 12) u76 76),Z465,Z465⟩,⟨(R u20 Z1418 20),(R (R Z5052 u12 12) u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2314 109),Z7001,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4326,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u80 Z1638 80),Z5618,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2513 113),Z7273,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,Z4675,Z1147,Z1147⟩,⟨Z1969,Z6374,Z1969,Z1969⟩,⟨Z2776,Z7625,Z2776,Z2776⟩⟩,⟨⟨Z291,(R (R (R Z3975 u12 12) u72 72) u76 76),Z291,Z291⟩,⟨Z1348,(R (R Z4960 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2186,Z6799,Z2186,Z2186⟩,(R Z2968 u60 60)⟩,⟨⟨Z528,(R (R Z4104 u12 12) u76 76),Z528,Z528⟩,⟨(R u93 Z1487 93),Z5176,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z7060,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z901,Z4379,Z901,Z901⟩,⟨Z1729,Z5809,Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z7490,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1182,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1182,Z1182⟩,⟨(R u39 Z1999 39),(R Z6458 u24 24),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2817,(R Z7680 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z314,(R Z4006 u72 72),Z314,Z314⟩,⟨Z1377,(R (R Z4984 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2224,Z6832,Z2224,Z2224⟩,Z2992⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4167,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),Z5262,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z7101,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R Z984 u84 84),Z4462,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1848 100),Z6010,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2589 49),(R Z7509 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z4885 u72 72),Z1236,Z1236⟩,⟨(R u100 Z2068 100),Z6538,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2857 64),Z7835,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4042 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1396,(R (R Z5008 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u124 Z2274 124),(R Z6920 u24 24),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u80 Z711 80),Z4211,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),Z5476,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z7150,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3359⟩,⟨⟨(R u29 Z1056 29),Z4519,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1864 100),Z6114,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7537,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z4607,Z1133,Z1133⟩,⟨Z1946,Z6270,Z1946,Z1946⟩,⟨Z2754,(R Z7576 u24 24),Z2754,Z2754⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1327,(R (R Z4928 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2157,(R Z6719 u24 24),Z2157,Z2157⟩,(R u113 Z2921 113)⟩,⟨⟨Z492,(R (R Z4086 u12 12) u76 76),Z492,Z492⟩,⟨(R u124 Z1446 124),Z5109,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z7013,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4343,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u80 Z1646 80),Z5645,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2517 113),Z7311,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z1974,(R Z6402 u24 24),Z1974,Z1974⟩,⟨Z2780,(R Z7637 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u72 72),(R Z3982 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1355,(R (R Z4966 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2191,(R Z6806 u24 24),Z2191,Z2191⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z536 u12 12),(R (R Z4113 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z5217,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z7083 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z930 u84 84),Z4414,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1749 100),Z5958,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2556 113),Z7495,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1187,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1187,Z1187⟩,⟨Z2030,(R Z6474 u24 24),Z2030,Z2030⟩,⟨(R u127 Z2828 127),Z7734,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z343,(R Z4015 u72 72),Z343,Z343⟩,⟨Z1383,(R (R Z4989 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2236,Z6869,Z2236,Z2236⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4176,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5280,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z7109 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3324⟩,⟨⟨(R u20 Z991 20),Z4479,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1852 100),Z6030,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2603 113),Z7515,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1251 u72 72),(R (R Z4906 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,Z2870⟩,⟨⟨Z406,(R (R Z4051 u12 12) u76 76),Z406,Z406⟩,⟨Z1403,(R (R Z5024 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6951,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z745 u16 16),Z4231,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z7177,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3375⟩,⟨⟨(R u93 Z1077 93),Z4530,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1868 100),Z6126,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z7542,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z4538,Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7552,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3839,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1266 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z6610,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2879⟩,⟨⟨(R u65 Z434 65),(R (R Z4062 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R (R Z5038 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u45 Z2304 45),(R Z6977 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u80 Z757 80),Z4239,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5567,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),(R Z7215 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z4650,Z1138,Z1138⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨Z2768,Z7588,Z2768,Z2768⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨Z1336,(R (R Z4935 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2175,Z6740,Z2175,Z2175⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z507 u76 76),(R (R Z4096 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1474 29),Z5132,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7024,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4354,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5719,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7336 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4733 u12 12) u72 72) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1983 39),Z6414,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2785,(R Z7649 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z300,(R Z3994 u72 72),Z300,Z300⟩,⟨Z1360,(R (R Z4973 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2199,Z6815,Z2199,Z2199⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z561 u76 76),Z4123,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z7088,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z936,Z4442,Z936,Z936⟩,⟨Z1763,(R Z5982 u24 24),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z7502 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1196,(R Z4764 u72 72),Z1196,Z1196⟩,⟨(R u39 Z2039 39),Z6498,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u64 Z2842 64),Z7789,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4028 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1389,(R (R Z4997 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z693 u16 16),Z4195,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),Z5434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7120,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3335⟩,⟨⟨(R u20 Z999 20),Z4494,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1857 100),Z6070,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2614 113),Z7527,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),Z4547,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1930,Z6190,Z1930,Z1930⟩,⟨Z2734,(R Z7567 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z207 1),Z3850,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1287 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z6643,Z2138,Z2138⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z4070 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z5045 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2310 45),Z6987,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u80 Z807 80),Z4248,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z7231 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,Z4660,Z1144,Z1144⟩,⟨Z1966,Z6369,Z1966,Z1966⟩,⟨Z2773,Z7612,Z2773,Z2773⟩⟩,⟨⟨Z270,Z3887,Z270,Z270⟩,⟨Z1344,(R (R Z4955 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2183,(R Z6794 u24 24),Z2183,Z2183⟩,Z2963⟩,⟨⟨(R Z511 u76 76),(R (R Z4101 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),Z5158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z7055,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩,⟨⟨Z883,Z4371,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5797,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z7372,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1179,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1179,Z1179⟩,⟨(R u39 Z1995 39),Z6430,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 Z2803 39),(R Z7671 u24 24),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z308,(R Z4002 u72 72),Z308,Z308⟩,⟨Z1369,(R (R Z4979 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2211,(R Z6823 u24 24),Z2211,Z2211⟩,Z2989⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5242,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R Z7095 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩,⟨⟨Z962,Z4450,Z962,Z962⟩,⟨(R Z1817 u103 103),Z5998,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),(R Z7506 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,(R Z4843 u72 72),Z1200,Z1200⟩,⟨Z2046,Z6514,Z2046,Z2046⟩,⟨(R u64 Z2851 64),Z7809,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z360,(R Z4034 u72 72),Z360,Z360⟩,⟨Z1393,(R (R Z5005 u12 12) u76 76),Z1393,Z1393⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6907,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R u80 Z708 80),Z4206,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u64 Z2452 64),Z7137,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3351⟩,⟨⟨(R u20 Z1009 20),Z4506,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1861 100),Z6086,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2628,Z7534,Z2628,Z2628⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z4603,Z1125,Z1125⟩,⟨Z1940,Z6238,Z1940,Z1940⟩,⟨Z2749,(R Z7572 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),Z3856,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z4924 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2151,Z6678,Z2151,Z2151⟩,Z2893⟩,⟨⟨Z478,(R (R Z4078 u12 12) u76 76),Z478,Z478⟩,⟨(R u20 Z1424 20),Z5067,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),Z7002,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4327,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u80 Z1640 80),Z5621,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2514 113),Z7285,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z4679,Z1148,Z1148⟩,⟨Z1971,Z6378,Z1971,Z1971⟩,⟨Z2777,(R Z7633 u24 24),Z2777,Z2777⟩⟩,⟨⟨Z292,(R (R (R Z3976 u12 12) u72 72) u76 76),Z292,Z292⟩,⟨Z1349,(R (R Z4961 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2187,Z6800,Z2187,Z2187⟩,(R Z2970 u60 60)⟩,⟨⟨Z531,(R (R Z4106 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1489 93),Z5185,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z7061,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z908,Z4395,Z908,Z908⟩,⟨(R Z1734 u36 36),Z5845,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2553 113),Z7492,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1183,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1183,Z1183⟩,⟨(R u39 Z2001 39),(R Z6462 u24 24),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u127 Z2818 127),Z7688,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4007 u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1380,(R (R Z4985 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2231,Z6833,Z2231,Z2231⟩,Z2997⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4171,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5263,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7102,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3319⟩,⟨⟨(R Z985 u84 84),Z4470,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1849 100),Z6014,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2590 49),(R Z7510 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,(R Z4887 u72 72),Z1242,Z1242⟩,⟨Z2070,Z6546,Z2070,Z2070⟩,⟨(R Z2863 u24 24),Z7844,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4043 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1400,(R (R Z5010 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6947 u24 24),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u80 Z712 80),Z4218,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),Z5494,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2479 80),Z7158,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3361⟩,⟨⟨Z1065,Z4520,Z1065,Z1065⟩,⟨(R u100 Z1865 100),Z6117,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u124 Z2665 124),Z7539,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨Z1947,Z6274,Z1947,Z1947⟩,⟨Z2760,Z7581,Z2760,Z2760⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z1328,(R (R Z4930 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2158,Z6734,Z2158,Z2158⟩,(R u113 Z2927 113)⟩,⟨⟨Z502,(R (R Z4087 u12 12) u76 76),Z502,Z502⟩,⟨(R u124 Z1452 124),Z5110,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),Z7016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4347,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1649 80),Z5658,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2518 113),Z7312,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),Z4703,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R Z6403 u24 24),Z1975,Z1975⟩,⟨Z2781,(R Z7638 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R Z296 u72 72),(R Z3983 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1356,(R (R Z4967 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2193,Z6807,Z2193,Z2193⟩,Z2978⟩,⟨⟨(R Z537 u12 12),(R (R Z4114 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),Z5229,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z7084,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z931 u84 84),Z4415,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1750 100),Z5962,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2557 113),Z7496,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1190,Z1190⟩,⟨(R u39 Z2032 39),(R Z6478 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u127 Z2831 127),Z7735,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4016 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1384,(R (R Z4991 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2237,Z6871,Z2237,Z2237⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z671,Z4182,Z671,Z671⟩,⟨(R u93 Z1529 93),Z5296,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7110 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3325⟩,⟨⟨(R u20 Z992 20),Z4487,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1853 100),Z6046,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2604 113),Z7516,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4907 u12 12) u76 76),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),Z6579,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2872⟩,⟨⟨(R u1 Z408 1),(R (R Z4052 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R (R Z5025 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6959 u24 24),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z746 u16 16),Z4234,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),(R Z7203 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3382⟩,⟨⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1869 100),Z6137,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2681,Z7543,Z2681,Z2681⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1116 u24 24),Z4539,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),Z6178,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7553,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R u29 Z1267 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z6630,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2882⟩,⟨⟨(R u65 Z440 65),(R (R Z4066 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5040 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R Z6979 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u80 Z758 80),Z4240,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5570,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z7216,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z4651,Z1140,Z1140⟩,⟨Z1960,Z6365,Z1960,Z1960⟩,⟨Z2769,Z7597,Z2769,Z2769⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1337,(R (R Z4952 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2177,Z6742,Z2177,Z2177⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z508 u76 76),(R (R Z4098 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1476 29),Z5133,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z7029,Z2329,Z2329⟩,(R u64 Z3169 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4355,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5720,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7338 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3730,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1175,Z1175⟩,⟨(R u39 Z1984 39),Z6415,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2786,(R Z7653 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z302,(R Z3995 u72 72),Z302,Z302⟩,⟨Z1362,(R (R Z4974 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2204,(R Z6818 u24 24),Z2204,Z2204⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z562 u76 76),Z4134,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5238,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z7089,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u20 Z941 20),Z4443,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z7503 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1197,(R Z4766 u72 72),Z1197,Z1197⟩,⟨(R u39 Z2040 39),Z6502,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u64 Z2845 64),Z7798,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4030 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,(R (R Z4998 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2243,Z6896,Z2243,Z2243⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R Z694 u16 16),Z4198,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5436,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7122,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3337⟩,⟨⟨(R u20 Z1003 20),Z4495,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1858 100),Z6075,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2615 113),Z7531,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z4548,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,Z6210,Z1931,Z1931⟩,⟨Z2736,(R Z7569 u24 24),Z2736,Z2736⟩⟩,⟨⟨Z218,Z3852,Z218,Z218⟩,⟨(R u93 Z1292 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,Z6654,Z2144,Z2144⟩,(R Z2890 u128 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z4074 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,(R (R Z5047 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6993,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u80 Z813 80),Z4314,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5603,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),Z7246,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1145,Z4666,Z1145,Z1145⟩,⟨Z1967,Z6370,Z1967,Z1967⟩,⟨Z2774,Z7618,Z2774,Z2774⟩⟩,⟨⟨Z272,Z3889,Z272,Z272⟩,⟨Z1345,(R (R Z4957 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2184,Z6795,Z2184,Z2184⟩,Z2965⟩,⟨⟨Z512,(R (R Z4102 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1485 93),Z5160,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z7056 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3202⟩,⟨⟨(R u20 Z894 20),Z4374,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5800,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z7390,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1180,Z1180⟩,⟨(R u39 Z1996 39),(R Z6450 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2809 u63 63),(R Z7673 u24 24),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4003 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1370,(R (R Z4980 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2212,(R Z6824 u24 24),Z2212,Z2212⟩,Z2990⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4155,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5243,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z7096,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨Z980,Z4451,Z980,Z980⟩,⟨(R u100 Z1845 100),Z6002,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2587 49),(R Z7507 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1229,(R Z4850 u72 72),Z1229,Z1229⟩,⟨Z2050,Z6518,Z2050,Z2050⟩,⟨Z2852,Z7810,Z2852,Z2852⟩⟩,⟨⟨Z366,(R Z4035 u72 72),Z366,Z366⟩,⟨Z1394,(R (R Z5006 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u124 Z2271 124),Z6909,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R u80 Z709 80),Z4207,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),Z7146,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩,⟨⟨Z1042,Z4507,Z1042,Z1042⟩,⟨(R u100 Z1862 100),Z6102,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z7535,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z4604,Z1131,Z1131⟩,⟨Z1943,(R Z6246 u24 24),Z1943,Z1943⟩,⟨Z2750,(R Z7573 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R (R Z4925 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2152,Z6682,Z2152,Z2152⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z481 u12 12),(R (R Z4079 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1440,Z5068,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z7009,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4334,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1643,Z5634,Z1643,Z1643⟩,⟨(R u113 Z2515 113),(R Z7308 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z4687,Z1160,Z1160⟩,⟨Z1972,Z6382,Z1972,Z1972⟩,⟨Z2778,(R Z7634 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z293,(R Z3979 u72 72),Z293,Z293⟩,⟨Z1353,(R (R Z4962 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2188,Z6801,Z2188,Z2188⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z533 u12 12),(R (R Z4107 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z7062,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z926,Z4399,Z926,Z926⟩,⟨(R Z1735 u36 36),Z5853,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2554 113),Z7493,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1184,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1184,Z1184⟩,⟨(R u39 Z2002 39),(R Z6466 u24 24),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2820,Z7718,Z2820,Z2820⟩⟩,⟨⟨(R u39 Z320 39),(R Z4008 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1381,(R (R Z4986 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2233,Z6834,Z2233,Z2233⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4174,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z5278,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z7104,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3320⟩,⟨⟨(R Z986 u84 84),Z4471,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1850 100),Z6018,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2591 49),Z7513,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4890 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u100 Z2073 100),Z6550,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2867,Z7846,Z2867,Z2867⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4044 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1401,(R (R Z5022 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u100 Z2279 100),Z6948,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u127 Z3037 127)⟩,⟨⟨Z722,Z4219,Z722,Z722⟩,⟨(R u29 Z1565 29),Z5499,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u128 128),Z7160,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3372⟩,⟨⟨(R u93 Z1070 93),Z4526,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1866 100),Z6118,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2666 100),Z7540,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,Z4614,Z1135,Z1135⟩,⟨Z1948,Z6350,Z1948,Z1948⟩,⟨Z2762,Z7582,Z2762,Z2762⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨Z1329,(R (R Z4931 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2159,Z6735,Z2159,Z2159⟩,(R u113 Z2928 113)⟩,⟨⟨Z503,(R (R Z4088 u12 12) u76 76),Z503,Z503⟩,⟨(R (R Z1460 u76 76) u84 84),Z5120,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),Z7017,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4349,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u128 128),Z5675,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),(R Z7320 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),Z4714,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,Z6405,Z1976,Z1976⟩,⟨Z2782,(R Z7640 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R Z297 u72 72),(R Z3990 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1357,(R (R Z4968 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2196,Z6811,Z2196,Z2196⟩,Z2979⟩,⟨⟨Z538,(R (R Z4115 u12 12) u76 76),Z538,Z538⟩,⟨(R u93 Z1496 93),Z5230,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z7085,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z932 u84 84),Z4423,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1751 100),Z5966,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2558 113),Z7497,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R Z4757 u72 72),Z1192,Z1192⟩,⟨(R u39 Z2033 39),(R Z6482 u24 24),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R Z2836 u103 103),Z7741,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4023 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1385,(R (R Z4993 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2238,Z6876,Z2238,Z2238⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z688,Z4183,Z688,Z688⟩,⟨(R u93 Z1530 93),Z5299,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R Z7111 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3326⟩,⟨⟨(R u20 Z993 20),Z4490,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1854 100),(R Z6054 u24 24),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2605 113),Z7517,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3826,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4908 u12 12) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z6582,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2873⟩,⟨⟨(R u1 Z414 1),(R (R Z4054 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R (R Z5027 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6966,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z747 u16 16),Z4235,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5536,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),Z7206,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3392⟩,⟨⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1870 100),Z6139,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2682 49),Z7544,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1117 u24 24),Z4540,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),Z6182,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z7554,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6634,Z2133,Z2133⟩,Z2885⟩,⟨⟨(R u65 Z441 65),(R (R Z4067 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R Z5042 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6984,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3087 124)⟩,⟨⟨Z776,Z4246,Z776,Z776⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5579,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),Z7220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,Z4655,Z1142,Z1142⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨Z2771,Z7607,Z2771,Z2771⟩⟩,⟨⟨Z268,Z3879,Z268,Z268⟩,⟨Z1341,(R (R Z4953 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2178,(R Z6767 u24 24),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R Z509 u76 76),(R (R Z4099 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),Z5142,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z7039,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3170 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5739,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7340 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1177,Z1177⟩,⟨(R u39 Z1986 39),Z6422,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2787,(R Z7661 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z303,(R Z3996 u72 72),Z303,Z303⟩,⟨Z1363,(R (R Z4975 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2209,(R Z6821 u24 24),Z2209,Z2209⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z563 u76 76),Z4135,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),Z5240,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z7091,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z953,Z4447,Z953,Z953⟩,⟨(R u39 Z1782 39),Z5990,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2578 49),(R Z7504 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,(R Z4771 u72 72),Z1198,Z1198⟩,⟨Z2044,Z6506,Z2044,Z2044⟩,⟨Z2846,Z7803,Z2846,Z2846⟩⟩,⟨⟨Z354,(R Z4031 u72 72),Z354,Z354⟩,⟨Z1391,(R (R Z5000 u12 12) u76 76),Z1391,Z1391⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z6903,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z695 u16 16),Z4199,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),Z5438,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z7123,Z2435,Z2435⟩,Z3339⟩,⟨⟨(R u20 Z1004 20),Z4498,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1859 100),Z6078,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2616 113),Z7532,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,Z4595,Z1122,Z1122⟩,⟨Z1936,Z6214,Z1936,Z1936⟩,⟨Z2745,(R Z7570 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,Z6658,Z2145,Z2145⟩,(R Z2891 u128 128)⟩,⟨⟨Z459,(R (R Z4075 u12 12) u76 76),Z459,Z459⟩,⟨(R u20 Z1415 20),(R (R Z5049 u12 12) u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2313 109),Z6994,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u80 Z819 80),Z4319,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1637,Z5604,Z1637,Z1637⟩,⟨(R u113 Z2512 113),Z7250,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,Z4667,Z1146,Z1146⟩,⟨Z1968,Z6371,Z1968,Z1968⟩,⟨Z2775,Z7620,Z2775,Z2775⟩⟩,⟨⟨Z282,(R (R (R Z3974 u12 12) u72 72) u76 76),Z282,Z282⟩,⟨Z1347,(R (R Z4959 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2185,Z6798,Z2185,Z2185⟩,(R Z2967 u60 60)⟩,⟨⟨Z525,(R (R Z4103 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1486 93),Z5173,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z7057,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z900,Z4375,Z900,Z900⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z7489 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1181,Z1181⟩,⟨(R u39 Z1998 39),(R Z6454 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u127 Z2815 127),(R Z7675 u24 24),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4004 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1374,(R (R Z4982 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2215,(R Z6826 u24 24),Z2215,Z2215⟩,Z2991⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4156,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),Z5245,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z7099,Z2382,Z2382⟩,Z3317⟩,⟨⟨(R Z983 u84 84),Z4455,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1847 100),Z6006,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2588 49),(R Z7508 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1231,(R Z4869 u72 72),Z1231,Z1231⟩,⟨(R u100 Z2067 100),Z6535,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 Z2854 64),Z7825,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4036 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1395,(R (R Z5007 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u100 Z2273 100),Z6910,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R u80 Z710 80),Z4210,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z7147,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3355⟩,⟨⟨(R u29 Z1044 29),Z4518,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1863 100),Z6106,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u124 Z2659 124),Z7536,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,Z4606,Z1132,Z1132⟩,⟨Z1945,Z6250,Z1945,Z1945⟩,⟨Z2752,(R Z7575 u24 24),Z2752,Z2752⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1323,(R (R Z4926 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2156,Z6694,Z2156,Z2156⟩,Z2916⟩,⟨⟨(R Z483 u12 12),(R (R Z4080 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u124 Z1443 124),Z5097,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z7011,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4336,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1644 80),Z5643,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z7309,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1165,Z4694,Z1165,Z1165⟩,⟨Z1973,Z6386,Z1973,Z1973⟩,⟨Z2779,(R Z7636 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u72 72),(R Z3980 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1354,(R (R Z4964 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2189,Z6803,Z2189,Z2189⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z534 u12 12),(R (R Z4108 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z7082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3209 u125 125)⟩,⟨⟨Z927,Z4407,Z927,Z927⟩,⟨(R Z1736 u36 36),Z5864,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2555 113),Z7494,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1186,Z1186⟩,⟨(R u39 Z2003 39),(R Z6470 u24 24),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u127 Z2822 127),Z7725,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z321,(R Z4014 u72 72),Z321,Z321⟩,⟨Z1382,(R (R Z4987 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,Z3019⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4175,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5279,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7107 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3321⟩,⟨⟨Z988,Z4478,Z988,Z988⟩,⟨(R u100 Z1851 100),Z6022,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2602 113),Z7514,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4904 u12 12) u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6554,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2869⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4050 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1402,(R (R Z5023 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u124 Z2280 124),Z6950,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u127 Z3038 127)⟩,⟨⟨Z724,Z4227,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5501,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z7165,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3373⟩,⟨⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1867 100),(R Z6122 u24 24),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z7541,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,Z4616,Z1136,Z1136⟩,⟨Z1950,(R Z6354 u24 24),Z1950,Z1950⟩,⟨Z2763,Z7583,Z2763,Z2763⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨Z1330,(R (R Z4932 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2161,(R Z6736 u24 24),Z2161,Z2161⟩,(R u113 Z2933 113)⟩,⟨⟨Z504,(R (R Z4094 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1470 29),Z5121,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z7019,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5698,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7332 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),Z4715,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1980 39),Z6406,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2783,(R Z7641 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z298,(R Z3991 u72 72),Z298,Z298⟩,⟨Z1358,(R (R Z4970 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2197,Z6812,Z2197,Z2197⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z559 u76 76),(R (R Z4116 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5231,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2358 109),Z7086,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R Z933 u84 84),Z4426,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1752 100),Z5974,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2574,Z7498,Z2574,Z2574⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R Z4759 u72 72),Z1193,Z1193⟩,⟨(R u39 Z2034 39),(R Z6486 u24 24),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2840,Z7743,Z2840,Z2840⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4024 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1386,(R (R Z4995 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2239,Z6884,Z2239,Z2239⟩,(R Z3023 u60 60)⟩,⟨⟨Z689,Z4184,Z689,Z689⟩,⟨(R u93 Z1531 93),Z5305,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7112 u24 24),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3327⟩,⟨⟨(R u20 Z997 20),Z4491,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1855 100),Z6058,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2612 113),Z7522,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3829,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1254,(R (R Z4909 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6586,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2876⟩,⟨⟨(R u1 Z415 1),(R (R Z4055 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,(R (R Z5036 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6968,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z748 u16 16),Z4236,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5537,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2500 49),Z7207,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3393⟩,⟨⟨Z1091,Z4535,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6146,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z7546,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25293 ok25293)
