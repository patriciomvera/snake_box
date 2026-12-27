import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s15536 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16846225624) (lf 90119) (lf 90119)) (lf 1107986125593821334) (lf 139104127639757) (lf 918839887703670814)) (node (node (lf 7453250302387237781643) (lf 1044943975133790228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 5436416009) (lf 2072827) (lf 116561118920788)) (node (lf 1543675913) (lf 122610110881991) (lf 3227975) (lf 1008916276150272072)) (node (lf 8486322024707295297670) (lf 1892581) (lf 918841538044854318) (lf 127553751908372))) (node (node (node (lf 1089541) (lf 7305577260705321746440) (lf 1089541) (lf 1089541)) (lf 9224227824150015983770) (lf 16175194347) (lf 12886393000)) (node (node (lf 10671480971) (lf 134155989073942) (lf 10671480971) (lf 10671480971)) (lf 5436448781) (lf 1024113) (lf 112163072426060)) (node (lf 10537312397) (lf 1827037) (lf 3408225) (lf 891797947497889800)) (node (lf 1417261) (lf 7315693605) (lf 116561320345684) (lf 747687708499165220))) (node (node (node (lf 1105927) (lf 1098987169856929800) (lf 1105927) (lf 1105927)) (lf 12953575607) (lf 62129722499121) (lf 1080976072030158924)) (node (node (lf 14161191059) (lf 108857020432432) (lf 14161191059) (lf 14161191059)) (lf 130855441318030) (lf 3293453) (lf 123157517156448)) (node (lf 15101075613) (lf 6510321741) (lf 3383707) (lf 738675560435449868)) (node (lf 61026184060967) (lf 16577847527) (lf 1135030262339436640) (lf 1071947981182058534))) (node (node (node (lf 13355835527) (lf 972886380558991372) (lf 13355835527) (lf 13355835527)) (lf 56630687899719) (lf 139104664461525) (lf 9298059827641410191404)) (node (node (lf 954862087049461892) (lf 15571026000) (lf 954862087049461892) (lf 954862087049461892)) (lf 1744981) (lf 3162407) (lf 112163071967308)) (node (lf 125905424130181) (lf 6376054815) (lf 138549740724348) (lf 747682759824424974)) (node (lf 12282388627) (lf 1080992019110232232) (lf 900825489059938332) (lf 138004280164422)))) (node (node (node (node (lf 1335429) (lf 130857454231662) (lf 1335429) (lf 1335429)) (lf 1548459) (lf 132507057823917) (lf 105563720499230)) (node (node (lf 42334217805837) (lf 134154915315732) (lf 42334217805837) (lf 42334217805837)) (lf 128107668906121) (lf 139104664527037) (lf 138551351476348)) (node (lf 153933104447496) (lf 135804116066455) (lf 3211601) (lf 1135024762298269782)) (node (lf 128104447385737) (lf 1925351) (lf 123158390014048) (lf 1071941933398343700))) (node (node (node (lf 1409392645) (lf 7305586267904576503816) (lf 1409392645) (lf 1409392645)) (lf 8389107741) (lf 16175194287) (lf 116561118822484)) (node (node (lf 11745353871) (lf 90165322580004) (lf 11745353871) (lf 11745353871)) (lf 120960038027404) (lf 3187075) (lf 138551351492732)) (node (lf 10551960965571011592206) (lf 1810587) (lf 3244397) (lf 118757658787848)) (node (lf 59926403915789) (lf 15638241445) (lf 138551351017507) (lf 118758262923300))) (node (node (node (lf 4764803079) (lf 1062924286098538504) (lf 4764803079) (lf 4764803079)) (lf 12953567420) (lf 132507124990184) (lf 105565197271084)) (node (node (lf 46731190509587) (lf 135255768793136) (lf 46731190509587) (lf 46731190509587)) (lf 62128917192781) (lf 3391773) (lf 918844288031883336)) (node (lf 319523) (lf 8389369885) (lf 107215269888028) (lf 1130512367516958732)) (node (lf 131403384938639) (lf 16577781927) (lf 138549404876924) (lf 14496784432))) (node (node (node (lf 7305658333200028598407) (lf 1108015260101345292) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12027736550504451858438) (lf 1135041812513980628) (lf 1135001672554086444)) (node (node (lf 100615985488019) (lf 16376463440) (lf 100615985488019) (lf 100615985488019)) (lf 134705007239381) (lf 3326247) (lf 116561118478420)) (node (lf 8412526037914533249156) (lf 15101321375) (lf 783720904101576748) (lf 127553751859214)) (node (lf 846776247694688404) (lf 15906726091) (lf 105563586281500) (lf 1130534361642156102)))) (node (node (node (node (lf 1335431) (lf 16846340328) (lf 1335431) (lf 1335431)) (lf 1564843) (lf 139104127590573) (lf 783720904437121068)) (node (node (lf 13758472331) (lf 738672807629848598) (lf 13758472331) (lf 13758472331)) (lf 127557845983368) (lf 1139548160517701820) (lf 112162266660940)) (node (lf 1302683) (lf 119311441764553) (lf 3424597) (lf 1135039055949430896)) (node (lf 127554691580040) (lf 1990891) (lf 109964250497096) (lf 747682760361295894))) (node (node (node (lf 303109) (lf 738665111048454152) (lf 303109) (lf 303109)) (lf 12685058221) (lf 1974385) (lf 138551351378044)) (node (node (lf 11745222791) (lf 118758262308900) (lf 11745222791) (lf 11745222791)) (lf 129757137707148) (lf 3449251) (lf 1008918478931624012)) (node (lf 8191210140077751713934) (lf 1826971) (lf 3482023) (lf 1062934733338279944)) (node (lf 846771849111306380) (lf 1892455) (lf 13087801470) (lf 91269867372582))) (node (node (node (lf 2617434119) (lf 127557845450760) (lf 2617434119) (lf 2617434119)) (lf 5704884297) (lf 1990771) (lf 100067101884460)) (node (node (lf 117110136283283) (lf 1071965570347958342) (lf 117110136283283) (lf 117110136283283)) (lf 7718232147) (lf 3408159) (lf 1080973874617516104)) (node (lf 1466531) (lf 14832804045) (lf 107215269904414) (lf 138004279689228)) (node (lf 1071961176664260750) (lf 128108608430249) (lf 7527046286976412385308) (lf 130852286480432))) (node (node (node (lf 13490004103) (lf 1108015260235563022) (lf 13490004103) (lf 13490004103)) (lf 15503909063) (lf 135805189939383) (lf 100067236102190)) (node (node (lf 118208171532423) (lf 16510681304) (lf 118208171532423) (lf 118208171532423)) (lf 990910679573217428) (lf 3309873) (lf 117660630106198)) (node (lf 1324114368157466630) (lf 1585320401457348688) (lf 900827139401121836) (lf 1130534357884059662)) (node (lf 1098981675319459988) (lf 1941613) (lf 1134992876461064220) (lf 14496784464)))) (node (node (node (node (lf 1597579) (lf 138005219999852) (lf 1597579) (lf 1597579)) (lf 1466523) (lf 9298226494919463764140) (lf 900815594260594734)) (node (node (lf 7527046286980775231620) (lf 118757322784790) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1663115) (lf 8523849825) (lf 123157382938720)) (node (lf 10478164980977407000588) (lf 119311374647496) (lf 3539287) (lf 738675560167014408)) (node (lf 11611234443) (lf 1990819) (lf 12215148670) (lf 138003206029334))) (node (node (node (lf 10000375941) (lf 1062924286098276360) (lf 10000375941) (lf 10000375941)) (lf 16980091037) (lf 7584210993) (lf 1080973873006903368)) (node (node (lf 1155209) (lf 1108015261711958052) (lf 1155209) (lf 1155209)) (lf 14966907023) (lf 3293449) (lf 1080981570527821910)) (node (lf 1843359) (lf 2056395) (lf 3219847) (lf 138005219180552)) (node (lf 8707709974640019669132) (lf 16040927463) (lf 109964250038344) (lf 138003206160422))) (node (node (node (lf 11208302727) (lf 1108015259832909832) (lf 11208302727) (lf 11208302727)) (lf 1459221259950292996) (lf 9224480056519836713138) (lf 1080969475228827692)) (node (node (lf 117110136283269) (lf 1062977068696698950) (lf 117110136283269) (lf 117110136283269)) (lf 14295916691) (lf 3178789) (lf 963882483328925772)) (node (lf 99517413531813) (lf 6510338135) (lf 109964250382408) (lf 138005084995596)) (node (lf 167133284016172) (lf 1080992019110461640) (lf 98966516514844) (lf 108862053679174))) (node (node (node (lf 900812293645844612) (lf 738671708118220820) (lf 900812293645844612) (lf 900812293645844612)) (lf 1646665) (lf 135805122822326) (lf 123157517598816)) (node (node (lf 963857191810515078) (lf 16510779624) (lf 963857191810515078) (lf 963857191810515078)) (lf 1540278906820018198) (lf 3227973) (lf 1135039060378615920)) (node (lf 127005875314855) (lf 843877) (lf 107213927465004) (lf 137998642053140)) (node (lf 135801968320663) (lf 68726792233005) (lf 1008906382693105694) (lf 138004547862608))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 130856380489838) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 1107989974220062870) (lf 139104127639725) (lf 1008911880251244574)) (node (node (lf 1155085) (lf 118757188567060) (lf 1155085) (lf 1155085)) (lf 128107668906183) (lf 2056435) (lf 117660630548566)) (node (lf 188437) (lf 135804250415303) (lf 3293511) (lf 8265096220299510841420)) (node (lf 92919941079177) (lf 1925349) (lf 1080971124630487086) (lf 138004279754772))) (node (node (node (lf 872488965) (lf 666607517010395144) (lf 872488965) (lf 872488965)) (lf 1548349) (lf 132507192090799) (lf 109963377967176)) (node (node (lf 1171595) (lf 135255500701718) (lf 1171595) (lf 1171595)) (lf 59928820162573) (lf 1024097) (lf 116561118937172)) (node (lf 8117414155484147122316) (lf 1810643) (lf 3514795) (lf 1130512367248523272)) (node (lf 26941055082509) (lf 827429) (lf 123158188548192) (lf 90170355744804))) (node (node (node (lf 1006706695) (lf 1107994369111670792) (lf 1006706695) (lf 1006706695)) (lf 12953575599) (lf 7583965233) (lf 1135019267558703180)) (node (node (lf 14161207443) (lf 118760543928368) (lf 14161207443) (lf 14161207443)) (lf 130856783528078) (lf 3244303) (lf 1135039059707527280)) (node (lf 1843393) (lf 8389369941) (lf 3506559) (lf 747682759690207244)) (node (lf 61026184060943) (lf 16040911047) (lf 123156242088032) (lf 138005219426342))) (node (node (node (lf 11208417415) (lf 1098987170125365260) (lf 11208417415) (lf 11208417415)) (lf 47833655336967) (lf 139104664461493) (lf 900814491930394668)) (node (node (lf 954862087519248516) (lf 129756868477008) (lf 954862087519248516) (lf 954862087519248516)) (lf 1531274456545771540) (lf 3211559) (lf 1008922877649223764)) (node (lf 99517413499013) (lf 8523603999) (lf 138551552704636) (lf 85221681004558)) (node (lf 16308953267) (lf 1080992018976014504) (lf 1008911880117026844) (lf 1062958374113345606)))) (node (node (node (node (lf 1597573) (lf 138004683096174) (lf 1597573) (lf 1597573)) (lf 1548443) (lf 139104396091597) (lf 963857190132301854)) (node (node (lf 9887797112474035109892) (lf 134155989057556) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 127557845983430) (lf 1139548161054703836) (lf 12886376574)) (node (lf 237595) (lf 8191327264458147414166) (lf 3244369) (lf 9298240000213807661152)) (node (lf 92919873962120) (lf 1990887) (lf 138550546030716) (lf 138005085061140))) (node (node (node (lf 2483134469) (lf 675614716265152520) (lf 2483134469) (lf 2483134469)) (lf 12953559221) (lf 16040943791) (lf 117660630450262)) (node (node (lf 1302671) (lf 134151424835620) (lf 1302671) (lf 1302671)) (lf 129756131049612) (lf 3195139) (lf 12886392958)) (node (lf 10551960982613777399830) (lf 1827027) (lf 3309933) (lf 138003205914632)) (node (lf 90673421238059478307651596) (lf 16443613413) (lf 138551351337084) (lf 127554355945508))) (node (node (node (lf 1543626759) (lf 1071931485487497224) (lf 1543626759) (lf 1543626759)) (lf 1630403) (lf 16175186156) (lf 918833291573428268)) (node (node (lf 5704491029) (lf 118760544010310) (lf 5704491029) (lf 5704491029)) (lf 1513271052884082760) (lf 3440925) (lf 954873085050912840)) (node (lf 1351843) (lf 15101305045) (lf 900827138327379996) (lf 85221547048972)) (node (lf 855780147877691534) (lf 15503777959) (lf 138551552360572) (lf 15570526256))) (node (node (node (lf 1122313) (lf 738668409583337486) (lf 1122313) (lf 1122313)) (lf 14430052551) (lf 1135041812513980596) (lf 98967724474414)) (node (node (lf 118208171532435) (lf 16510681168) (lf 118208171532435) (lf 118208171532435)) (lf 121510599237781) (lf 3457325) (lf 1008923977160851542)) (node (lf 8412526040113556504708) (lf 1827031) (lf 878297596391964716) (lf 138004279705614)) (node (lf 1098981675319574692) (lf 16040943819) (lf 7527172387765978988572) (lf 134153707413574)))) (node (node (node (node (lf 1597575) (lf 1071986464089030764) (lf 1597575) (lf 1597575)) (lf 1564827) (lf 9298240007368016167116) (lf 105564660367404)) (node (node (lf 11610988677) (lf 1044926383081701398) (lf 11610988677) (lf 11610988677)) (lf 1679563) (lf 14093884496544365527102) (lf 117659824799830)) (node (lf 1269907) (lf 123709622509769) (lf 3359063) (lf 698134917183275016)) (node (lf 127554691563656) (lf 1925315) (lf 123157517459552) (lf 85222217875478))) (node (node (node (lf 9463472261) (lf 8707601867903835865096) (lf 9463472261) (lf 9463472261)) (lf 12685058205) (lf 62129856946257) (lf 12886278270)) (node (node (lf 9597722761) (lf 127554355331108) (lf 9597722761) (lf 9597722761)) (lf 16040681671) (lf 3178761) (lf 112162400878668)) (node (lf 1302685) (lf 1728715) (lf 3252619) (lf 1130533257969762312)) (node (lf 1062952877763674276) (lf 7449927751) (lf 918844280247222307) (lf 891803996086911014))) (node (node (node (lf 4765048839) (lf 1062968268442927112) (lf 4765048839) (lf 4765048839)) (lf 6778626121) (lf 16577896691) (lf 900825490133680172)) (node (node (lf 99516339626117) (lf 134153706799174) (lf 99516339626117) (lf 99516339626117)) (lf 5839151123) (lf 3440927) (lf 1135017070146060360)) (node (lf 1351717) (lf 16980353237) (lf 900827138461597726) (lf 1062934733606715404)) (node (lf 1071961176664227982) (lf 132506789388457) (lf 8264916049926136627228) (lf 16375832624))) (node (node (node (lf 11342520453) (lf 675621313334919188) (lf 11342520453) (lf 11342520453)) (lf 14430036103) (lf 135805928259798) (lf 1135012670891589678)) (node (node (lf 118209782210711) (lf 135255769677932) (lf 118209782210711) (lf 118209782210711)) (lf 1098999269653364884) (lf 3350935) (lf 1080987068757049440)) (node (lf 100617059377319) (lf 15101321433) (lf 918828892922937388) (lf 747682760227078164)) (node (lf 100617327796375) (lf 68727060930637) (lf 105564391850014) (lf 15570526288)))) (node (node (node (node (lf 1335443) (lf 134156391768174) (lf 1335443) (lf 1335443)) (lf 2056371) (lf 1957999) (lf 918829992770109486)) (node (node (lf 1171471) (lf 127553415806998) (lf 1171471) (lf 1171471)) (lf 1679437) (lf 1040497) (lf 131953475960944)) (node (lf 10478164998020038606868) (lf 123159866687688) (lf 3359067) (lf 747682759421771784)) (node (lf 15772000427) (lf 8929278100447367282850) (lf 13087719550) (lf 138004279771158))) (node (node (node (lf 11074117765) (lf 972886380290555912) (lf 11074117765) (lf 11074117765)) (lf 1564735) (lf 62129856716849) (lf 1135017068535447624)) (node (node (lf 9530605704) (lf 972886382303821862) (lf 9530605704) (lf 9530605704)) (lf 16040648847) (lf 3326217) (lf 117659959017558)) (node (lf 15101075615) (lf 1663131) (lf 3391869) (lf 698136016963354636)) (node (lf 1062952877763625100) (lf 16577798375) (lf 1080976073842098252) (lf 127554490163238))) (node (node (node (lf 13355786375) (lf 738667310071709708) (lf 13355786375) (lf 13355786375)) (lf 1459221260487163908) (lf 139104664576213) (lf 1135012670757371948)) (node (node (lf 810733704834072708) (lf 134155989467206) (lf 810733704834072708) (lf 810733704834072708)) (lf 14430134419) (lf 3195173) (lf 1008918479602712652)) (node (lf 95119098552453) (lf 8523620447) (lf 112163273637964) (lf 135250333237260)) (node (lf 12282405043) (lf 1080992019110461608) (lf 1008906382558887964) (lf 138001997496390))) (node (node (node (lf 1006739467) (lf 81369229557780) (lf 1006739467) (lf 1006739467)) (lf 5436416071) (lf 1112522164304265398) (lf 12215287934)) (node (node (lf 963870386419851410) (lf 1108016366055440492) (lf 963870386419851410) (lf 963870386419851410)) (lf 1540282755446259734) (lf 3293509) (lf 131954281267312)) (node (lf 100617059360903) (lf 876645) (lf 105564794544174) (lf 118757658886164)) (node (lf 855784546461073558) (lf 110016382146554406048989228) (lf 1080963976731164702) (lf 130852286480464))))) (node (node (node (node (node (lf 1106053) (lf 129757942603884) (lf 1106053) (lf 1106053)) (lf 1564861) (lf 139104396091621) (lf 1080969474289303582)) (node (node (lf 24740957888523) (lf 127553281589268) (lf 24740957888523) (lf 24740957888523)) (lf 119310502125705) (lf 2056427) (lf 123158188687456)) (node (lf 188425) (lf 119311441649815) (lf 3342663) (lf 8855446073854818779212)) (node (lf 128104447402149) (lf 1876163) (lf 12886376611) (lf 1062934734143586324))) (node (node (node (lf 2483101701) (lf 972858892499451912) (lf 2483101701) (lf 2483101701)) (lf 4094009373) (lf 16175194343) (lf 123157517500512)) (node (node (lf 11745222791) (lf 1108015260772433942) (lf 11745222791) (lf 11745222791)) (lf 7315496973) (lf 8389533793) (lf 123158188703840)) (node (lf 1302559) (lf 1810635) (lf 3162467) (lf 85221278613512)) (node (lf 59926672416805) (lf 15906709733) (lf 123158390112352) (lf 891802896575283236))) (node (node (node (lf 1543577607) (lf 118756383260680) (lf 1543577607) (lf 1543577607)) (lf 12819292335) (lf 132507192107241) (lf 112161461354572)) (node (node (lf 7748434236364146507923) (lf 134153706717232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130856783495310) (lf 3424537) (lf 131953610178672)) (node (lf 123158188507292) (lf 6241820701) (lf 783715955829489692) (lf 85221546786828)) (node (lf 61026049777679) (lf 16040911015) (lf 1135039060579942512) (lf 108862053597232))) (node (node (node (lf 13355901063) (lf 127552744718348) (lf 13355901063) (lf 13355901063)) (lf 1468220762355195910) (lf 139104664330421) (lf 8855355984270085161004)) (node (node (lf 1237015) (lf 130856380121168) (lf 1237015) (lf 1237015)) (lf 134704738771155) (lf 3227943) (lf 1080980471687282772)) (node (lf 125906229502117) (lf 15101321431) (lf 11275624574) (lf 891797947900542990)) (node (lf 16308920467) (lf 7449976939) (lf 1080969474155085852) (lf 1130533262130511942)))) (node (node (node (node (lf 1138823) (lf 16846323944) (lf 1138823) (lf 1138823)) (lf 2056381) (lf 139104396091565) (lf 1080950780444147742)) (node (node (lf 9887797121270128132100) (lf 135255500685332) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 118760746303624) (lf 1139548161054703804) (lf 918844287226576968)) (node (lf 253979) (lf 9076798001593970114710) (lf 3375445) (lf 1080987064327864416)) (node (lf 127554691580068) (lf 1892547) (lf 13087703166) (lf 138005219278868))) (node (node (node (lf 106501) (lf 972859992011096072) (lf 106501) (lf 106501)) (lf 12953559213) (lf 16040911023) (lf 123158188589152)) (node (node (lf 1433743) (lf 891802891542118436) (lf 1433743) (lf 1433743)) (lf 1062970472097464460) (lf 3219847) (lf 1080973873946427464)) (node (lf 10551960982613777399822) (lf 1827019) (lf 3162479) (lf 127553751810056)) (node (lf 130303739125901) (lf 15906676901) (lf 138551552901244) (lf 1062939682415673380))) (node (node (node (lf 2617368583) (lf 134149546049544) (lf 2617368583) (lf 2617368583)) (lf 1663171) (lf 16175186152) (lf 98967590256684)) (node (node (lf 99516339626131) (lf 127556637032518) (lf 99516339626131) (lf 99516339626131)) (lf 1513271053890756680) (lf 3473693) (lf 963880284305670216)) (node (lf 1368227) (lf 15101305037) (lf 107212853723164) (lf 118757658820620)) (node (lf 1071961176664260774) (lf 132506789404873) (lf 918826693429919772) (lf 16846225456))) (node (node (node (lf 1188989884648439812) (lf 972886380693209102) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 15503794375) (lf 1103514964915290292) (lf 1008906383766847534)) (node (node (lf 118209782145171) (lf 135255768793168) (lf 118209782145171) (lf 118209782145171)) (lf 134704738771093) (lf 3178801) (lf 1080981571198910550)) (node (lf 1324083581831888902) (lf 1826975) (lf 98967590559788) (lf 1062934733740933134)) (node (lf 1098981675319574676) (lf 16040943787) (lf 8265042150715703230492) (lf 135253219041350)))) (node (node (node (node (lf 1204363) (lf 138005085782124) (lf 1204363) (lf 1204363)) (lf 2056383) (lf 9298240007368016167084) (lf 918828893258481708)) (node (node (lf 13758472325) (lf 891795194960723990) (lf 13758472325) (lf 13758472325)) (lf 15772262603) (lf 1040509) (lf 1080987067951743072)) (node (lf 1269899) (lf 123709622493385) (lf 3408215) (lf 698136016694919176)) (node (lf 3154485291) (lf 1925283) (lf 123158390030432) (lf 118757658902550))) (node (node (node (lf 10000343173) (lf 891787497708060680) (lf 10000343173) (lf 10000343173)) (lf 16980091061) (lf 62129856946225) (lf 918844286421270600)) (node (node (lf 1171597) (lf 1062939679261327396) (lf 1171597) (lf 1171597)) (lf 13624729743) (lf 3211529) (lf 1080980471016194132)) (node (lf 15100797085) (lf 2056403) (lf 3449251) (lf 1071941932593037320)) (node (lf 1062944631225090188) (lf 7449927719) (lf 918844288233209928) (lf 91269867634726))) (node (node (node (lf 9597689991) (lf 1062977064535949320) (lf 9597689991) (lf 9597689991)) (lf 5167980549) (lf 16443662547) (lf 918839888643194924)) (node (node (lf 117108525670533) (lf 135253218426950) (lf 117108525670533) (lf 117108525670533)) (lf 14430150867) (lf 3490079) (lf 109964048711752)) (node (lf 10773348923200854310916) (lf 16980353229) (lf 107213927809068) (lf 1071941932861472780)) (node (lf 1369155862660497452) (lf 128108474212521) (lf 105565197139996) (lf 16510050352))) (node (node (node (lf 13490004101) (lf 972859992816402452) (lf 13490004101) (lf 13490004101)) (lf 15503777927) (lf 135805928259766) (lf 105564794241070)) (node (node (lf 118209782145159) (lf 135255769809004) (lf 118209782145159) (lf 118209782145159)) (lf 1761367) (lf 3547567) (lf 1135030264285593696)) (node (lf 96218610196615) (lf 15101305049) (lf 918841537910636588) (lf 85222083657748)) (node (lf 105015642742935) (lf 68727060930605) (lf 105565197156382) (lf 16846225488)))) (node (node (node (node (lf 1597587) (lf 138005220016238) (lf 1597587) (lf 1597587)) (lf 1400987) (lf 69826438324271) (lf 12886376616)) (node (node (lf 9961448981879698046982) (lf 1062968269382451222) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 5436448843) (lf 1040481) (lf 138550545727612)) (node (lf 10478164998020038606860) (lf 778323) (lf 3318163) (lf 1130494775062216712)) (node (lf 15772016811) (lf 1876069) (lf 109964049014856) (lf 1062934734277804054))) (node (node (node (lf 11074183301) (lf 1044943974328483848) (lf 11074183301) (lf 11074183301)) (lf 4228243487) (lf 7584194641) (lf 109962438099016)) (node (node (lf 1204243) (lf 118758396526630) (lf 1204243) (lf 1204243)) (lf 130856783528134) (lf 3195149) (lf 1080987068085960800)) (node (lf 1581213) (lf 9224371956932425629850) (lf 3416479) (lf 1130484879725854732)) (node (lf 1433647) (lf 15638257863) (lf 1135019269370642508) (lf 138004279902246))) (node (node (node (lf 10134610055) (lf 1098968478427414540) (lf 10134610055) (lf 10134610055)) (lf 1459221260487196676) (lf 139104664576181) (lf 105564660023340)) (node (node (lf 954848892909928580) (lf 135255501094982) (lf 954848892909928580) (lf 954848892909928580)) (lf 16309182611) (lf 3227941) (lf 1080976073640771660)) (node (lf 99517145063557) (lf 6510338079) (lf 123156577935456) (lf 138005219213324)) (node (lf 12148170899) (lf 8855486620552901755048) (lf 1080963976596946972) (lf 138003206422598))) (node (node (node (lf 11476787339) (lf 1062930883168043028) (lf 11476787339) (lf 11476787339)) (lf 4899528713) (lf 1024123) (lf 109964049154120)) (node (node (lf 963870385950048390) (lf 135256306712684) (lf 963870385950048390) (lf 963870385950048390)) (lf 119311441748167) (lf 3342661) (lf 138551351033980)) (node (lf 8486285992611741450374) (lf 827427) (lf 900827139535339566) (lf 118757188919316)) (node (lf 1107989974220161190) (lf 139104396091627) (lf 100066162360350) (lf 16846323792))))) (node (node (node (node (node (lf 1204357) (lf 138004548878444) (lf 1204357) (lf 1204357)) (lf 1548467) (lf 132507057823949) (lf 1135012669817847838)) (node (node (lf 42333143932939) (lf 1062930883168305172) (lf 42333143932939) (lf 42333143932939)) (lf 128106595147913) (lf 14020088513050138345532) (lf 131954281709680)) (node (lf 172041) (lf 135804250415255) (lf 3178833) (lf 1080981566769725526)) (node (lf 128104447402121) (lf 1876131) (lf 123157383241824) (lf 1130533258775068692))) (node (node (node (lf 73733) (lf 8707529810309797806088) (lf 73733) (lf 73733)) (lf 8389107757) (lf 132507192058031) (lf 112163072311372)) (node (node (lf 1171591) (lf 747687703466000420) (lf 1171591) (lf 1171591)) (lf 129757137707210) (lf 925793) (lf 131954281726064)) (node (lf 10551816850382935736334) (lf 2056413) (lf 3309923) (lf 137997836746760)) (node (lf 59926672416781) (lf 16443580645) (lf 131954281570416) (lf 1130512369127571492))) (node (node (node (lf 2617319431) (lf 127552476282888) (lf 2617319431) (lf 2617319431)) (lf 12819292319) (lf 132507124990184) (lf 7527055302971760164908)) (node (node (lf 1220629) (lf 14496170032) (lf 1220629) (lf 1220629)) (lf 53331750395977) (lf 3375389) (lf 138550679945340)) (node (lf 303139) (lf 6241755165) (lf 878297595318222876) (lf 891797947766325260)) (node (lf 131403384971407) (lf 16577781959) (lf 131954482593904) (lf 10402529328))) (node (node (node (lf 13356032135) (lf 135255500619788) (lf 13356032135) (lf 13356032135)) (lf 1468229558448218118) (lf 134705544077493) (lf 1080958477025542188)) (node (node (lf 5838725143) (lf 129757942218832) (lf 5838725143) (lf 5838725143)) (lf 119311307530389) (lf 3309863) (lf 1135023667215827028)) (node (lf 8412490009117514285188) (lf 1843423) (lf 13087604862) (lf 85221681266702)) (node (lf 134702322458773) (lf 16040960235) (lf 1135012669683630108) (lf 1071965573368102982)))) (node (node (node (node (lf 1204359) (lf 16510681243) (lf 1204359) (lf 1204359)) (lf 1564851) (lf 132507057627309) (lf 1134993975972691998)) (node (node (lf 11610988683) (lf 1108015260638216212) (lf 11610988683) (lf 11610988683)) (lf 127556839325832) (lf 1139548161054572732) (lf 954875283268862028)) (node (lf 1286299) (lf 123709622509781) (lf 3391829) (lf 1135030259856408672)) (node (lf 1044928033423917192) (lf 1892515) (lf 12886392995) (lf 738675561106538518))) (node (node (node (lf 172037) (lf 8707538817509052563464) (lf 172037) (lf 172037)) (lf 16980123837) (lf 1080995317913796782) (lf 131954281611376)) (node (node (lf 10671480971) (lf 972886382169604132) (lf 10671480971) (lf 10671480971)) (lf 1062970472097464460) (lf 3293443) (lf 109963377623112)) (node (lf 86441664369572064459407374) (lf 2056415) (lf 3342703) (lf 138004279656456)) (node (lf 130303739076749) (lf 16443547813) (lf 12886237310) (lf 1071946881670430756))) (node (node (node (lf 4764852231) (lf 135249057677320) (lf 4764852231) (lf 4764852231)) (lf 1728707) (lf 16175169768) (lf 1008906383632629804)) (node (node (lf 117108525670547) (lf 1062958370958999622) (lf 117108525670547) (lf 117108525670547)) (lf 5839167571) (lf 3359007) (lf 1008916280579457096)) (node (lf 1400995) (lf 16980386013) (lf 105564056305694) (lf 127553751842828)) (node (lf 1071952929991475342) (lf 132506789404841) (lf 864785696924467228) (lf 129752774836272))) (node (node (node (lf 11342520455) (lf 118756785913870) (lf 11342520455) (lf 11342520455)) (lf 13490512007) (lf 135805995245751) (lf 1135007173333450798)) (node (node (lf 100615985488007) (lf 16376463576) (lf 100615985488007) (lf 100615985488007)) (lf 1098999269854716114) (lf 3244337) (lf 1135024766727454806)) (node (lf 10847144907794593103878) (lf 1843297) (lf 107215270019116) (lf 1071941932995690510)) (node (lf 1098977826827436180) (lf 9224444023324234301610) (lf 1080949680932519964) (lf 138005219688518)))) (node (node (node (node (lf 1335435) (lf 135255769178220) (lf 1335435) (lf 1335435)) (lf 1466539) (lf 8855504637150434525356) (lf 1080958479844114476)) (node (node (lf 13758734477) (lf 1044943975268007958) (lf 13758734477) (lf 13758734477)) (lf 1925323) (lf 8523849841) (lf 1135030263480287328)) (node (lf 1286173) (lf 123159866687700) (lf 3424599) (lf 698140414741495816)) (node (lf 11745468587) (lf 1990851) (lf 131954483052656) (lf 118757323137046))) (node (node (node (lf 11074084997) (lf 74772159791112) (lf 11074084997) (lf 11074084997)) (lf 16980091053) (lf 7584211025) (lf 1008916278968844360)) (node (node (lf 1171593) (lf 135250936725540) (lf 1171593) (lf 1171593)) (lf 16040681615) (lf 3227913) (lf 116560447389780)) (node (lf 1581215) (lf 1728667) (lf 3187075) (lf 135250333204488)) (node (lf 1062952877763674252) (lf 6912794663) (lf 1135017070347386952) (lf 118758397141030))) (node (node (node (lf 10134560903) (lf 135255500587016) (lf 10134560903) (lf 10134560903)) (lf 1459212463857270788) (lf 16443662515) (lf 1008911881190768684)) (node (node (lf 117110136348821) (lf 127557845958726) (lf 117110136348821) (lf 117110136348821)) (lf 16309199059) (lf 3522847) (lf 954875284074168396)) (node (lf 1315106069256880132) (lf 16980353181) (lf 12886278307) (lf 134150821609484)) (node (lf 167133284016174) (lf 132506789159081) (lf 918833290499686428) (lf 16846340144))) (node (node (node (lf 13490266249) (lf 8707538824106122330132) (lf 13490266249) (lf 13490266249)) (lf 8486466154191170060422) (lf 135805928128694) (lf 12886393012)) (node (node (lf 819742003734659206) (lf 135255904026734) (lf 819742003734659206) (lf 819742003734659206)) (lf 1540282755446358038) (lf 3195205) (lf 123158188245088)) (node (lf 127005338443943) (lf 123709958095064) (lf 1135014320024813612) (lf 85222083919892)) (node (lf 135802505322647) (lf 62129722466349) (lf 98966650732574) (lf 129752774836304)))) (node (node (node (node (lf 7158066364012550996100) (lf 630578719991365640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 2056363) (lf 13503521126143666995246) (lf 112162267005004)) (node (node (lf 1215997189164187654) (lf 135254426959894) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 7315529805) (lf 8523751521) (lf 109964049170504)) (node (lf 85837127663780156267462668) (lf 104576584825608356753915930) (lf 3375457) (lf 85221278351368)) (node (lf 8633859947400709554314) (lf 893029) (lf 112163273834572) (lf 1071941933532561430))) (node (node (node (lf 738671712145571973) (lf 8707754990291166740488) (lf 738671712145571973) (lf 738671712145571973)) (lf 8523341855) (lf 7584194609) (lf 954875282463555660)) (node (node (lf 10134659219) (lf 1108015261846175782) (lf 10134659219) (lf 10134659219)) (lf 122059348295822) (lf 3244301) (lf 1135030263614505056)) (node (lf 1843357) (lf 6510321749) (lf 3359103) (lf 698140415009931276)) (node (lf 26941189316623) (lf 15638257831) (lf 112163273293900) (lf 1062940781927301158))) (node (node (node (lf 11208351879) (lf 134149814222860) (lf 11208351879) (lf 11208351879)) (lf 1630279) (lf 134706483601589) (lf 7527172396562072010796)) (node (node (lf 954862087519248530) (lf 1108015263993659462) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929188018558074372242) (lf 3309861) (lf 1135019269169315916)) (node (lf 125906229469349) (lf 8523604055) (lf 131952670957680) (lf 738675560569667598)) (node (lf 16308936883) (lf 1049465172316979368) (lf 100066028142620) (lf 127556637646918))) (node (node (node (lf 13624500363) (lf 891794095449096212) (lf 13624500363) (lf 13624500363)) (lf 44535120453641) (lf 1040507) (lf 112163072409676)) (node (lf 963870386419851398) (lf 135804250415315) (lf 3162439) (lf 9298167929425630068808)) (node (lf 8486322021408760414342) (lf 13060808272824844976162) (lf 918829992434565166) (lf 138003206012948)) (node (lf 1107989974220161174) (lf 132507057873069) (lf 900825489194156062) (lf 16846340176))))))
set_option maxRecDepth 524288 in
private def p15536 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdf6028837c824f120449a411b8216046a086c10d024d04b6086812c82db11f42434157828e055a08ec10b0239047e085811e8233042c08c412f821a04ba095c10d025504a60868128829305240b6416f829205ba23fc47f0925135e27a84d6897713cc25d40038a3a000a260c51d09810c7e2a0831e897b14cc28544af8a7212f21bfc52706fd0c7e28d831e800712bc00148a9809e261a453c06512a92246029897e88b3120c22c415587420552248c0531295123e2408490818b044c062419f829e067a0bec14d02f9048e087812282d7052c0b54169829605a20b3c14b02cd0fbe24283ee891b1204247448b8902123216fc481091509de1258276849f093c16f4131822204c205ec3c7017921e6033891c8377085c10881fc8143028400f41b5836a08240dd4285864a0b0a101c28504960c0c101486b87ce104a418c245120914f605b82c089d313cc274453785260ab2287c293057913b629e850e89c324dc19e80c305bd05c60a481708303018c0a681f903010c260a4896285cf25dc28742c5869a0b120f8c06503e10ae6173833c82ff0ae419e40bd849601941848276805322c44598029017a016c4c040bd805220c405e88311166262c01440bd80ca25ea014c8b300520eec45b4029915202f40bf883100b2229c456805510d601040df897f09c214dc2768879005209e445983df074a25d445a4879817a05fc037883082ff05fc45642c585260cf2160c2c1065a0b1242dc1a7073e0a944b3452f8a6a075227dc149131902f605e88ac898700d403c44b9883e13a4279852e817b02f40bf8831114e22a41db8053029212e443581bf02de139429984c3013e01ec42d44b982fe02dc418417f84fa00a205ec0bd02fe22da05ec891116600a413c81051062061c05e417f91660efc0a6802903f205fc0c3827d106100a601484fb00c221ac02d883100ce229c02088a9029206fc4b684b90a3a139c0b644fb805213ec459485b8172216a311c14912e118661b383768a03114c23944fb8a0222c402c8057051201bc27d4501915a20c4020897b00c625ac45344f1874a0f9c222841681fb0de413340299166250401440bd80f200d40818878813b08b40d8402981fa20c445988ad013a00a414488b0805301e401a803310f2216c0818891016e22a443580bd0052229a05ec3bf09e20e741ef409d830e229c454809d112202e405e885a813b0edc029897f09d202e405b84f310b621ac282807b013a039c13444ab813e255c280412587760f6a05ec029016e21aa014c3b700a605240df807b02de027427184e9024a14e427984ab0a0a09a417a894d01f221e405e8029000513ee45380b7115221ac0df86230c32253c1228217039513c601683bf029a05f40de83e107be10c41d288b5054a096427d851d09e222a40d381d4931b05bc0eb85358a6a13821bec37d06f205c24c5c105112207c4458496787ca0fea0f8c3bd04960a0c0f8450392ce140a4c4c36b067924b612583bb050624b24c3c3b304cd25be4b784e0930b0de427f4983829a05fa07ec8b3128203f4456497d876e13fa07ec049004e01b425d84f30a0a25f445888b713060414083889110f20c1c07e498383f225ea4a0c9811161134626484d089ef250427b4981877a092c1418277060622da4bfc149076e05c24bec94b114d25ee082889092f3009c27f49778a7a14841b84975887e075a4b9c04912d7009c4b5806c92e306fc0b7496f8a6e12cc4b6c02700d925ae25d84f30a0a252a4b4c121007224ca4b3c51d09cd25961c8842e92c707040b749618a3a12e24afc05700f1080e1e3805b04ed0806100820f040525761d383de92b700dc02d8078813b05240df816f013a256627289578a66130a4aac397071607c6182827683df001407c40ff83e2081c0f740fb81fe003c07d495385260afa298c0bf01b513ae29884ea92a30f9c217494f848a07ea4a6c0bf01f10e0e1c08383085d05560a3802b0352055223cc0d703d911de23b838b08f106061e4818088b30b5c22c44ff809213fa4a5c3b704cd25260298268928f05341e2839a928b1494259494386ce0afa26dc06d09b6250629c84b489df14cc27745358a6e13b227fc26700da13fc29b84b28a2314d4288493f87720f6a49ec53709fd24ee194833b055124e60a38154926f120c22a833c926b11942474933817e037222dc46108b60e6a498c361021a039c094892f85ee12c426944978dee1bcc24b86f489230d5424840e38902123c248845307560e6a06fc0df000e038a256c003095a12aa262c535098924b618182769257078c110477183b607f207ec0bf01f914b629b852c8edf1dc43b7833c9253147427d49278a72136a040c115010124961a684cf85260aa206ac0d5099d248e0a6818092430a4c16140d58a82147a067c0d5019e007a48fc19703a124760a683cb0301246e27c84bf8a6612fa294c5330a5124662298468922f0d3c48ac2351227120424849118a7213da289c5410a25145e2648520896312c428b43e389f6147426f43e187c20e041f1490f829e0544110490d832e06da264c53d0991242e0ac823103612426126824f0679241e16782e2920b076c0cb82310441240e26c85258a6e1382254c4a90a4a0dfa29dc53d0a75148e2a084ce89ab148c26a453f8a8214fa480c295054d23fe1f7821d0679) (q (ReplayFast.packedGroup 6 0xcec19482ad0b7626e60d389b88b771d2c22085bb0e8206944dcc9a70ae516ee15d87470e96044c08a814b003e269c13d855b0b7616d44dac07707ae0a3a2bac16702960e1400f4573822604542b98575003d26be0898115135e26d400f49b786760ca415649b5841608740db814b0f5a1d4c0d1833b06520abc4d68572935f082c10e81b713521d4c19d8329055e26d44d787ac936b1efc12587e3076e00b41c28167100a062439889b384fa13fa4d4c33b02260ca408a814d003e0e1415789a90ea626bc3d681671363061440249af834615d44d6c2a10fed15561d181a3005a092c3f18555030e1cc44d2c27d134926ae024806c93530ca419d82af13460ca419d82af034a15d44d3c2a5053e1d2a4d2c0490a39268e1c289a3034e0a942ba49a38e82059c4d0c1850e9d15ae08981150ad615a400f499f834a1d02094c0e70251049e1a98235024d2676044811c81e312141f5833c81d703ac078801e933710141fe839a93231174231839a919b0e2c1c0846c908f211c13e88cc930305cc0e7497b814e09cc160497986020afa464c23909190bfe17f833c83a70d5c464416b875e05aa0e7c1d30422073a4bac40b054d25961a7891291fb0b6c06248f584e6254a479c22f122523b605e84f503f9237e1c58964919308e448948bf885202b416148b9859e0bda204c299014602021ffc40907fe0e6a434c23710d1223e049888e915b05640f448a5877e0f62447c08f003d21c60ac818a90d30d3c40c485982b207aa418c271073520662068912902f0f042394491842206ca158c2e506790a1e0b981ca83cf0e8c4c641d7875200dc0b3408b850e22b2028c05110b2009c0f381d701160aec46f805110b223b413f82b100d9079e0eb808b0576237c028885911da09fc15888f503ce12d42598927127a124413388bf06f2061445c802502ad15061db816e8a3b136c4c6437d86f205ba158c1d70116014442c80490561079e04581d700a221640f382bb1301079e0eb808b03ce0ac615d88de82e30bd40b841e783ae022c0908541117d048602f851c8117079c4bd805110b221c4021802700da12d42578819022e0484434807b01160a8447641e792f6014442c88710086009c03684b5124e20640f3803d1172096e1d1815683cf25ec028885910e2010c013806d096a249c40c825b056222e40f388fc84b725ec028885910e2010c013806d0966149425a89111032205c45f80df0a620b84452837d04b52066028899110b1205e028885912f2014442c88c9102e22e40128871008625d425a892711fa041c479888f05da25a41d1898d10d10ac61d182b0902f014442c88f51032205c0c2899b106200f44c8499b80a225e442c498f807a0ebc0f3816887db0fb40cf4979820a229247dc023008601b2180c30105fa0cf20ebc1d711e9141614d825883af014442c81d711be141447d81d711be0ecc028897910b1075e028885903ae01144c788a483af23b402888591336009c0eb499b80a20a0442c41d7919223ec476843b00a2216403684b7097a266c0eb886893370a84165417f856a05fa184c3b50611075e05a887100a2216401388c911f6070c0288859008625d425b84ef0872075a4bac05110b225d403649998536265e1d1825891230e8c44849958766008c27f4295852a0fba4c9c1db03fd2646083888e838b0ed402381c500da25140b7498f83e223ca4c0c50511bd25ee028885912eb0a04476483180c620c24abc3cb02f9141613f88ec813f12f4165405180a202e443488ed11e623d414482ab054218d413d88df00b607c4261809f1149014647a8187117e25ec02888c9009a25d4282409f8206223a028c8f511e6232404f8957117e0edc1da88df11f607c415d88a510e201440df814892af23cc14483b1030e257447e409f91e60a241bc8819102e138c272892712ae027c45f8059030e260426188b9005e223a04fc8f311920edc1da88df11f607c415d88a510e201440df809f12eb02e44ba498d8056068c49c402f805e055a4c5c289006e06244af4987806e01e24c1c05900f126060c4803700b220c24bfc3a902cd25ee05b887092ef0b544c4497580f621a2418c3bf0752260c0be81691062059a4b8c36b12410ac6018815685570aac19282b092db0edc02981c109d125ae1e580ad02f9028605f80a1129914760e4851c85d7091c0ff42b985d60ae2454c4430595141e1208248895700b415080fd859614242838911127a03f2027c04f1152070c255496383b607a20f1c1e308b106760ce839a92b30cc419d82be92ab0e24209413186da04c248dc39f00f600b40d3808d12360962177c36f0289038617780e092970ee41d2844507b522c645882ca92830d341bb493785260a9a49ac34f05bd247627086188a07048404040d181a20312134c431059505c60b8850304d124161b68247026114160df850491ff0eec1ef48b78776140245ac14d003d22ce1bc8258916312f427c48ad80b613ca3d3c7a50f4e0cf2448c2a104b103f607e825890b70f0c13b4541892214e6281889089d313a4248432b86560ccc15f4533888a0f62293c491076e06fc2744505813e25640b744e98a0a13a40b7451d878a05f228dc27b115d138619084e08a170d9c4a944f5879609da279c3bd04ed138619282be892724242704487890a23fa23ec43510b5) (ReplayFast.packedGroup 6 0x13fa25dc20b065212ea27ec27904fa1f7c1dc83d880f70cec19882bc809f01ec02744ef87ce251a1cac1630361054e3e5833b02260ca408a8153072a007c3e382a90e8a0a8410582130492167a25dc45109190e563e4820b043a052c0d88395028e0e9419d833106520aa420b84450faa24b415e44a99276105a0a9c7c900421d140a983b1077a1f144d9871f05121f1c49d82a104f601cc31a41538042051c3a2821d0416054c01a803d0e3e06c43d182a50fa21f1c140899511221f1427e81f109761e4c022806c855f09e414189950f890a961d2833b065211141f382a9082d054e0a383a50e8a054c22283e702aa0a243e3893b007e0a8420b816302b6187a0a9c7750e8a1f4415280370e3e1f1c140899502a61f12152c03f0512051c1d2807307bd05561d2853282a707c40808792828f051c3a287cf02a605540d482a50f4505560a3815302aa0a9601b803d0e3e0a8e083877482ab0ca419d82af028e1d143e782a5073e054c010820b043a06dc151871f0f460a941cf815509be24a412c83e585021f1a151c7a3004200d43ba810f1272137c49482a304b90ab604d8958828f051c0a982ad0e6200dc105821d036e1d4c4cf87f706520cec15782a109510ab60a381530ea6008415687ad007a041c3c242ad83ce137c49482ad11221fda156c2810fed0a8e06585d083b301ec0464147841608740db8153028e0764277802106760ca429382ad0e4a02ec0d382a308820e7c2a3827907c9151e32f82bb04f61c82293c4ef06520cec15781a70a8d12a601a80370416086425444ef8676082c19482190e2600dc01a82af133e269c254c1e90c9511461d383d887cb22c412c41d983b20f943a3806b0892051a1f2c1d902a60f9413f874a87cb0084024806d096a244401083e488930aec05d43a185761f7a0ecc33b06520ab40ec81a7041608740db89a70fe61104227866483b3051c0a9802108920e844d281d900d602ec15d87ea83b30e844c684dd09de12fc0d38021134e0234000851d04f20e9c1dc81a707b210c40ec4449828e069c0a9820b043a06dc228844902ba0ca419d82af134e192a224c1a700d6082c10e81b706760ca422482ad005202ec220866507ae0aec32f827f0f49121e12c847d89ee01b2228c20b043a06dc0d3820b042609243094435854a246a1fdc06b0175051e10e8213028e02b40e843e5873e269c12c41d585021d2a0a3c153041608740db847d133e149c21a83fb028e1c641f281d50f410f9623e83fb028e1c64105821d036e054c2938435133e0f940c98451096e13bc0ec445180420cec1988329066e11440368049008a1e9c3c781f10f51114608287a90f1e07c413e87a488930a8c01443e58892185a0a3c147041608740db815308fa149c1f2899f086a15520a3c3fb041608740db815308fa149c4cf832906620cec19b848700421d0438983a11272136429281470e86011c184414787ca1d041d08021127213640a3800900161d3c1df8573095211441cd83a70ead15ce1d9875b0e8e24b43a643fb841608740db815308fa149c4cf85730e820e8421a83e500420fec49c457386520cec0a982af041608740db847d133e151a2aac3a102aa0fee26e8529134e0fea2a3c2a50a5701cc30a4527933e1ebc1d0875502aa137c494875500420cec0878329055e0a942e8825904ba12e439a803501961e2225cc2810ff511f60a9820b043a06dc19d8329055e11f43aa82a5034e18540ae864a82fb0efc0be447d86520cec1578153006e0084105821d036e0f9421a852708fa1c4c25c874302fa0efc3a7447d886a069c152839f08fa191c332852b038224a412c84490e3614d614087b4889305f41df84488a4f05742a3852683ab07041da804703aa14d40b74547834e0a943254527886a0f9401b8713097226843a144b983820ed402384b902dd054e105821d036e0cec08982130652045429385550296054c2ba85bb003e0abc12585730a8e069c4d187550e8e1d0c0e6843503821d3c2c1818907ae1c4c13e857c8a8f0ca419d82af043a043c1098753102626c40e687bf0382160404485468ae7082c10e81b706520cec15785730aee26b43a94577841608740db8329067604540898555055e15cc0a5801f0b76054c29382131346073445a89a88aab149c105821d036e044c1098329022a1cec4db899f0aaa07340a6801f122615e424a85768aab267c2b98113022a15ac4d488b510261eb40e087bf029a007c2aa8804916b15ac2b9833b02260cc408a82a30ff60af40e0824b116a1ed24d4c9a70ea5267e4d4899f0ea526a60d181a70f591dbe3b781c3037e1f023b7c33b06620ca419b876103821dba39dc20b043a06dc19d83290f9e1cec3a24527841608740db833b0652149c3e787450b761cee15687a3035215cc15187c68b771d143e7820b043a06dc19d8113065204540a58575003e0abc12582a5073e00b43e285bb0b6a096403b84fd0e3e12ec4d545bb84fa1f2c0c4871e8a4f082c10e81b70676044c1948115135226bc2dd89b9029615d400f82af049626f43a1873b0e8e0134293827d0e9e062438949bd834e26fa4dcc213041608740db89a90b76072c4d7833b065226e44de49bf854a15ca4dec7430e761d040df81a50ad526e615689b893770cc412582be8aeb044c08a85748b7726bc105821d036e))) (q (ReplayFast.packedGroup 6 0x1db40a3875309761cc4140804300da12d4493815689770874105810f022a00cc0d98098855b0e8c01884db127106fe0a38753022604540a5803b09761efc27e81bf003e092c3f182ad016625cc39842ad828e1d4c08a803b0676044c0df814b1376007a0dfc1470ea606fc15680b50ed906fe02084fd09761efc02d80610e621db401387cf037e01b427d84b289fb1474284805b09f914260a387530076052c0898115003e092c27ec27b0fc512ee19d83310976017c28444bb828e1d4c01d814b0676044c1988115003e092c15f8449828e02d43a9414789761cc427e876d0106051c02e84488a3b0a0439844bb89fa1db404184ba89fb13f4398809b0676020c19882bf00b6051a27ec09b0676020c19884fd005a142603382be89fb0a0402187bf11f612cc27d81bf0f9d13ee292814889cf0d8c09644bb80aa051a1d0c27f074112de3e387fb06121ed2257c06712ad12b602d82be89570cec19882c2889304143ce42cb8e361c7c39a8219838213ea042c02d010a029c38a41d5838214bc1844153874a04861dc8532810b026c05d402d810a051c0ea8219005a1fcc0c3894a805b02140ea814d02a6044c08a84490242061c0c182cb0f561f7c150802d03460e8c49c827b07c60962090c14703aa0cec1948085029a0aa410c894b0242054c224821d0226082c08a82a112b2092c00f803703621eac0d1852a889308640a3844912961d3a224c08503aa061c3a74219810a075410c833b06620af40a68113022a0b2e1258073003d08660ea821d0426086403d42a584960af2000c2a100010756224820b043a12ac0d88153028e07543b782a50ed206fc3dd41e78f4206fc3af41d5895a084c10e81cb041612ac0d8810f03aa15a42a28089127615fa0eac1e702a612b4109821d0396075410584ab036202140a3833b02260ca408a82a90596007c25784b703461eaa25bc0730c2112be19d833109e20b0a256c21d041612ac0d8814706760cc419482c3055213c43a744ab810a0cec0898331022a052c01b801f04960afc224c0b701090b2e125808502a61d1c15080b704961ecc10e821303961d940df858083cf0214089811503aa1f6412581e7029600dc00f41e78f6a1d2c0428153043a082c10981b10052068c05b81cb0ece06fc30880730ad5075612f808501930cec198808d816e0afa042c0c90e4a07543ec8049004e054c3a5808506760cc415e82bf059625f43da808d03ce00a2165c1d501921f6413e87248193051c0a981d5010a0e9419d821d04160cc4064829b0596009c15e82bf088a13c40d884fd011a0a843a3897d0e850b2e06482a10e2503260a3815303aa021419d832901921c4c39082a900f613c40d08443000102360c28120800309ec01682cb0956142400084af01190cde05680ba84af0e9412b40c98502032212bc3e7088a0ee425d84148193075406487470092009c07ec06d096a24444c282588193054c011844902a60754042814706760874105833106520cdc06481b10f4e265412b40c98192008c0a981d5010a0cec19482a901fa139c0c287b3008e01b425684b689cf0454089814b0c2a156c00f81630c3d12b625e88a881fb054c0118049088603f2064c153028e0754064808484af0a943d740c983420cec1988329055213c415e40858676044c0878329022a1d3c39687f30fbe008c13f80490542139c0d187ab02960aa414785eb0b6616d4042801f007a1e0406484b500d9032648884ad0192095a273c74f0e5a1fcc3ef82a104fe0cec0898329022a139c3d5814b05520a3c32f85b5003e058c34644e7809209fc01181e7930a14720eac15303ce1cb40ea81150226092c0a6801f00421d3c3f984490f5600f4254c1070f011126140854683cf07540a3821d04160e940f383e7088a252c0c281b1095108664ab896b03a1079e0ea821903ce0cc419d82c307961124271c2810fe1086610c82830416084c124832906620ddc08781110289086619d83290552082c10982190e261c9415082490d910866198833b0586075410c818512d508660a9833b03aa13d419482a9028e087410581b1043207c43a687a90346197c15087f084330cc419d82c30432138c082873e89c7068c2714219874a0f2c0a6824b04260864056887903fe11bc1cd866307b20ff424a866089c704143c744b9879611261ee80ad12450f761098219125a07c40ff41d5889207540f3c729125a1cda0eac1530892051c1d2824b06760874089820b065204540f38743008e0754154802700da12cc292830909ce1d52134c06d128a0c220eac1d503cf11241de824b04d209e40a9833b06520aa41ee84b90a6a011c18484e3124e155414081e70051155608981150296007c01e8281020e1dda1eec147074a0874089820b022a0f9c222841707ba06c40ad814b003d09a60a98449028e0e94125833b043a044c1058329022a0aa413484e787ce111420b81b10296007c0ad894a84d3008c1de84e7008e01b425984b70a4a12f418487fb0542206c401828304d21142273c4e7022a044c125814b003e00f4080c77302021e440f887b689cf008c27387b50f42151e0f383e31121139e011804700da12d425989270a4a0c240f387ae8893054c3a7872d0fe61eec27384491011139e02380230612139c4b0828100d9013e3a187c10f66013c3b045278766) (q (ReplayFast.packedGroup 6 0x13361b1823f025512ee11f84e6885b0f34136828e88570ea41d380fe852f0a5c4bb417782ee073a077c42b085a0e6a074c0ef01d2007a1f6c22b048501f603e83ec89731bd424a86f685ab0b5417944b785b60cf2152c46505490b0e16182c1052e20c225ac1e9075e07b20f3c297083107260ed81e681af035c15280ff03be0722256c54308fd0ab60f5820f049106ae15681aa85e30cd419382f080f70b3c1b0807a89570d14065811a89531bcc248c49b0ded11f6248824888f3103422544498196241a121c243049100ce118816300650076005801d01b910ee11884630822122a211c26d05810ffe1df8192850f0ffc143839a883f076c0fd41658462059202bc05701ed0fee13583ef86d60af21f2c217036105960b283a703d50ed61dd8474806700cc0d843b383ba02fc0f443a1846a0b8a1bec40d00950dee20d847e866305640da430984d60a32175c90901c50b8e205848e859709ac16042af890a066c11042ad89d61332069c46903d9033606680d3003d0a9611984788547085c104821d03390a1e14b83ee833b243c0ce822084d30934152425785ae0bca0cfc07d033d079e123822083af056402581e883ab0ccc15341c982be0e6a0e2c421084a0e6a0dfc1db05d505be1b582c282af108c213839a82ab0cfc171412986c204a20a9c23110b10136026862281630894058414986ce2502090c05712990456117896482030d5c46440fd8312075a064c06709e902c61a3899c813f05cc4a7408581e6241203dc92f0255018e10882050365017e1b080e70255013e12282868097085c10381590365010e1f8844a808305640c9403b822604542544021837e0084394803b0086016c194403b804200ec02182830e5900ee010871f010a010c125814702260454396804b0e32052c01d80b1035e007c38d825700821cd4392843b076a0b2a025c021010a02d4010814700861cb438f808506760cc438a804b04ae0b0a025c1f10e2e012c0a380310746092c0d080931272055c26c871b0a4a0c240a987348087032401083a1010900960298100804700c41d189388043051c07e802304f20e94090807b01fa051c19d8331004200b4030804f0585008605a8147049600840ab80fd077a087410981cb04d212aa011c0250742008a012c023016a092c0108157004a011c0218760804b092c01081150226009400f80230296092c010815702aa009c03684b509662444292805f00c60a6c4cb825903ce0df2031c0210496055c0a5805f004e01b4259852502aa043c08a809903420ab40f3814880bf043c08a87a100be0a8c1564025804603f40a3824b0042055c0aa810f022a0104030804f0ede00940d780990536009c03684b509662444292852d04b212dc1bc816f0f820dec221841e809f0ef41d2844504de0f62012c025009e25bc25b4025821e04543d78025055a01b40d084b5013224444cc404f821e045421d804f0342026414d805f0612027c272405f8f42009423e8996809f075415687a080470fec0aa804f005a01040a380fd0e8e008c03684b30a4a256402f87b30612018c3f3404f804e013a058c18502cd013e027825f0741013e12f814701fa00b4027806387ce11141dc80b0809f012403684b30a4a00b40aa81c5009e018c27f83b3020a1e7a027c25f009e1dbc2a041c5805a017c4be84ff07661f02058c33b066202c4217415581fa051c15781c50fa205543ea41c5804e07143e281c90a4d05561dd8154855f0abc0e283a186760cc405a82be855f03f41d08147074a00b43a2801300220abc3e883e707720e6c3e984530fa90e860e2806b051902c605882be839309fc3e341c587ca07240308763049600840ab87b101fa051c3e4828302a61f4401381c4839303f40e487c885470a6c22441c9925a1f52010c005005a00e4151802100f603f41d083bf0042051c19d833104d2072415f43a18042051c07e821d042601ec1dc8269015a072a080c3b709d10086002802d01fa051c19d8331077a0404010828302aa02d41614021877a138c023803b0042051c03684b5096624442928309074209643d4880305360ab40d084f0874300ec0a38379074605bc3d781bd04d30f9c12dc445085d04060838100805f0e8c017410181fa00140168101028e00e43bd83bd000a0cec198828302aa12e4161410181fa00140168039020103f607e82810fe503f607e87bb04b61f7c13483b7074109a607e87bb008e09a40358147095a1eac0c8816684b703f43dd804704d21f2c0138147021e045412d800500c212b43b4806d0f5612d425981af1222149404c8623053622ca12dc24b04d2044c08a825b0f5612a60a5803b003d096e07e87bb008e009c03684b5124e096a07ec26901fa092c254815681fb009c0a3810f022a1f7c02484bb0f5606bc01d8099053603f225dc049095a12a601c84a8895b0e8c013810f022a01b415684b50342244428280988893068404c43a1804213fa134c02d0892017c1d083fb095a00b402087cb0e9e1eec404802304d10e86016844900be0fec1d087df0e9e1eec011897c87430e843f944ad8fbe09fc3f9444992b20fee016806107f5013e02787b082cf00ec1d681af02cd06fe0df8329817200b20dfc33b066201542564147828e1fda0abc113022a0534033801e828f06fc3d683a300620ca419d82a70892) (ReplayFast.packedGroup 6 0x114070400180021f8405f8001004e02bc036804902960ea40b387e5073e0a7c12c84f90a5200940d0816100ce1fa20b0c43312cd009600083a9004a1214241814b12fe002c0b040bf815e01b4000814b017e0ea402281670fca0a7c1748067890a120c1dc839b0902019a0b3c001008a0ea4057806d004a121424184810296059c3a482a100ce05861cd83bb0fdd02fe05f80010fc102fe05f80e1849602bc0368025090a087c24182150296201c0b383ad0ea209941cd87cd05421ef41e1880b039a070430d40bf80921cbc05b876b01721f3421a8750808f13dc02340af80021f6c02287f4811b16b4041c4950b61019e2df84950b7900060368049004a1214241814b0002019c1d48083053e18d42ad839b07720eec1e6864108662072041c067075202bc06380250ffa020c17881070e4e0a2447f87fe8107120c240846880cf06f4000806d004a1214241814b00ce1fd414f855b0c820e6c219880b07822042033c4e7000301b40248025090a12040a580010ff20eb420987f5090a120c240808d079a0e6c2b184950acd00060008067015e031c00082f100da020a000c0af00da000405f808382c2031c012820d064e020c15081230c7e032c2e640bf890612041d78468800302bc063806d064e0cd4179814b065e120c19c8485004a012412f83af00020c4418785590c6a18dc1cd82c90c72109415e4001875e01240128485090202fc0b38413083210c40d080e100021d72070c483116e0f1423987cd0f7a0f040ec40bf900e22dc02840af80da009424080e1017e0a8405740bf81c2009405f806d090205c414f80ae82e300944c78161804a20540b3875881c3009405f898f0ff902fe05f877902c201b40248025064e0cd417982f101c21e0a0b0c025053e0a843c381670e79038631a8311116e1e3205fc0bf09061204234878a817f0ebc3c540af8c8a12543214067875e00942418481131e019a046c63d092a18ea033c2f108d10126033804904fa09ec393404980ce012439182810fb501b60128339064e0aa40b382a680cf019c02a832f00920ce415f406784f200944c34049804a011413f872f04f2256a022c14b075211f2012c08d004a06141bc8025008a06143fa4045804a0614024814b008a0ebc13287e0808b01b40128185029609741438265073a05840af80670f36009c14f8045090d019e033817104960c9c19a80bf003e038410f8339060a253429880af0a050a1e0248025030a1f82132c4850906092c143425d809200940c284850906052c3f0880704960f2c1d6839a80db00940c2808d0e5d01260128185011a1cbc012818504ba00940c2804904be009c03684b3127a012413282f510220f241f1406d804a061403643c989060f240fc847a878b120c1dac3c908e50de6397827f85021fd20ecc96d101505c60838782804b00942428483029609fc0b8824b073606f61d7880c82e3009413f87bd011a1f840ec8171037909fe0de83c707820ba2036c08d03b201b212ec27f0fe906f64088025811a085410d8025079e0eec1e881fd037a1abc24d86ac837b052c1d4847d097d00960a583a908fa0de41da848509060e6c01284830fde11cc18387dc804b09f412e87d70f8606f41eb802512da20720dec4810379097613e848308e60bd418387b90a7209721bcc3b5011a052c39783a906f20eec39c437988fa1c8c38e84830e7205c41bc83c482e30edc029848302e211ca23ec4850906092c27441bd8b6e12542dc4025890a10bc0de802487c704143cd43b5843608540fd808d043e12040c883b507c60ee40e687c30fae20740e0866f092a19c21f1c14b043608540fd808d03220ea41da848509060e6c0c8824b08fa0f8c25fc73904fa1fba23ec21b042a07ec1eb87d70ffe110c2cb43e3843608540fd8590878b1cac13e87dc876b120c1da420385da11a2046c20306720cbc0464379860e11ca101c1891022080c40041d98fc209f4397404d876e0134481802283470ee41e2818e805700ac0d181d907c613041bc84df13190f8e02681d9097e1392023c04700d909761db8948806300c412e42ad840a081c05e80c903f5037611582ac801f003c06e422d845a11f212ec3e304b90d6608c851706e10cfe117848a85cf0cfc1ac82e7120d100611782e2852b100414a412f847e04ba0b7c16f0581087610e802107e2082c0db40a186d625e202ec05d014114ce03288ec83ff08140ff400d801a001404c435b86b60d741ac860a8a5f20dc13e88c08a5b0324160430b86d60c2a13bc06504ed0a1e1e5839a82df05bc13b420f8736066c14341eb841e08140f541b3829606ca174c32f06720af2068c2d901a1077e0ef82e8839304440e441b3829e06ca295c49d0da9149e11e86708a3b052c28e4525812a007a068c1dd01a1116623381ea85d3117c22c42b185d20ac228ec14d0315035606a812a8a1309dc1c5824e896b0e2c1c0846881a712d40694505872e0e1423644ff847a017a1a8c35308b61232190c35105e50a161908284831b052c0a6818c89fb102c16f44fb845e141a27ac3d7089d13ae117848c89d30ef41cd41c78d2a126c34c407d838e01f2273c3f1089d05a60d883ad02d107860f0822082d300dc0b444e3875206d226dc3a708d5134626880b081bb001406e403d846a002c4c881ed007a07aa26cc0350315)))) (q (q (ReplayFast.packedGroup 6 0x3aa07bc01103dd033e00881a0813b0044067405d80220612022c01100b9007e008816e803700440b34017803e00460088017013a05340a580b90315004600b8011008a03dc00d414f85720c6200bc1a50aae005c07b81430abe159424f855c813b053c0a5809d002d07ce11a846c804b0d2c01241e1869618620e5c44d07ce113a0d9c1f503e608820d4c3a7074a0b7a0bdc037130501261228197039605ec24082370092061408981e0809308dc2408245032e08744958048834f0d7c17d4119868a04620c6c34b034d01661448058825f0d8c0974109842204220a0c1410bb9054624082ea807b0dac10b400b838a002a004c0090079042610f821481ef08dc20681b2817b0d5427e406b861e0a72022c5ab092a16ba008c18d002e00442ce83d70037169c24d85ae8023005c02280e50a3a004413c80b700d605340a7801b02a2052c0d480f70a9e013c2bd80bd03fa08142d784cd09a6131408480c703d2161205ec23d01ca02f42d78363099a13542a1837b058101160a680450402163a0d4c1390b4612742d7412386ae048a022c51d016e06340a68151035207ec1348247040a0e3c1c3827907b216bc1b5849d092a168c2d5834f008a0ddc2228303058106a61c7839908e9005e00b82410b32050c24e8592834f0c5430c40178286005c25184950b85005e00b81430902172424e85c0834b158424a8564802f00240a7801102a2005c0d2822f04fe0884010802d07e2123c04c41a58546069c0d2822b0ad9069615181a5034f053c0088151065208820d2c22b05460b0c05c83870732052c23581a50352069c45541a590ba069442f42c38042243c115858b0286128c2c342a3829a052c0c585610286128c2ae429d86960132143c28704fa0a0443f4287904209ec411427f821e120411c890e84d30e3c0a6839908e60802132c2651056041c439426582060414411414182821a9a12ec3a71231050612e81410d79097624e86c484b309ac1854049832e247c0e5890d009206c2126c2350919092e073807a81c70f0448983e701c5083e1f383c302cd03561ae80d506e1002e005820e8433002c1a840cd80160332074c00b01d103be00580ee81af002c06b421780160b0a0e2c00b03890676005819c842b002c1514203801613ba0abc00b02ad03ae00580ea83df002c4cd41a180162642067c00b019d0616005888e80bb002c02e416f8016116a071c00b01c5059e005839a803f002c00f405980b2061c26141618002120c106848104360e9c10184da8233032c08c411b842e08240f4409180160244292404980160eb4277403b801600ec016401d800e07ba009c49d0dc1002e00e800b050e0682005c00b003a01240d0400b803a06841348013001611e205fc0c70235023611284aa80db08fc02f4049894e0972015c0ad039d004e009802b0092002c12580b50581012612682a9042a0aaa015c01d0342004c200826880270074005838d0496004c126806d057a05bc024836b013604f418d802b0ae216d42dc85530a96134425d406d803a0684005824d07f601b40468317024e12742c6408d80160e4c1c2841908960582036c00b049601b4160408391d610dc47b401d817e002e00581a1011a0504041800b0342023400e85ad06e60612046c265043209640b3808c84b30964132c00b0286068212cc2650aa216c412c800b0342131c29184bb013609fa12cc00b0342086412c8869092a16b213fc24b049a250a132c00b02720682033c28906310066167829d063d002e24e800b050e09a419f88f306a61414153859a80170a1c10c827f0b7e002c16385b900ce159a005c21904fe04f42a685bf0016022413285788017086413f800b00320ba404c8265881a0992174c219088a2192101c20303d10a9e1158506850f12742d8427f8432059c134c49d04cb128c2e542598a9215bc058859e842b0e4c1c28215082d0866126824b04b20afc1b381a10432097624e85c684b30e341c980ad085d08661c68393085e092c12680ad057e0d9c25381a0823b08940d3811c842b0d5420a41d9820e21d20e6c40b03a5070611b840d091506f611b8818834306842d2416786aa059a0d0c5890456141c2ca41238472048a0c2c481021e0d5c484404b8096054a0b8c0cb06b100761c28397027e050c2a48619069e0d2c00e85a108d2032c4444167849a25d2070c34f0c3101e61a7804d86ca0dda015c02b02e209e41c6838507b200ac13d804d11c6038403c8171030e22f41db8053034210c4222821902cd013601580e100f205c40c3827b117a06240c281a1009a02dc4374023834a008a026c1a5009900ae070824b00f200ac45d818711ad00ae12581bd115e038446588c3017200ac1508860837b092c03c80e10312235a03cc0e104f2004c0058078834309ec46341858496146c014417184f623820b3c27b11c905860b0849f093217120b0c5c7094a172a070c24b01c220ec13d884481c30a04125827d119502fe1b38268805702e405b8861005621b2057c1db046222b2036c0b70519019e12589b48093092c126836d01560afa023c3810712105a022c91303a60d3c0a24027869e13aa012c31506ed00060a58001008e09941ce8025008a02fc05780490f9a009c14f8259088222c2023c0af004a012405f8001008a1ef4013839f053e011c12c40258002) (q (ReplayFast.packedGroup 6 0xa9c360407d839e1b6c3528131024e1b8c0e386f7046a120409982470392178c11280cb023e131c289808500fa1baa042c35f059e02ac17b407d810a02a40cf807d03eb0ff4225412d850a04b20e7c6a50147180c0a281c702621bdc15286e302a21bac051810082a308fc12540a388c61174051412d815a04b2015c4290055028e0a8897b014600f2098c67909f61a1208fc5e3039e0d1c08f40ab81ca02ac09841c783ea1af40fa81c7054e1bca0fac49b0d82124415381c6816302340588702806f0a4c089836b12e2254c01b8273012214da0f2c0a7002d06660cc8408839f195c04485e282ab117407b412d846a1234489846308ba052c07b844d077e073a08cc313061103562eb80cb0d1d004e005801301aa127413540d5893a1a42005c0d5001609a200cc0190542046206ac13701a9006600c84c6822f127409640d580160354085c13d04d1035602a800b05e20d6c08b824101aa0b2424e86fb045e042a06ac34101aa0dc429084c905de02c411c40d586820ba4073823f01a9045e005826905e208dc24e810b8a0e079200cc10b0031002e0aa813302aa127409e81f50016015410f821502aa074c1fe810106de1a2c09380cf062e045c16386d5079a09b4145411781ce0d0406a823d0cea045c19c4155844201540058215093a0cfc09b85e9052e132c288868b024e1ba416780cb02a908861b7814500aa002c10a8221093a08541b782e7024e0a9c18b822b08ee17f4073889e85cf08542ec822f05d6131c29185f700be08ec1244221843e08bc24e85070d75085618d822102560ca4122836f034a09fc10a82a70621085624c806d09a20cd2095c4a30429002e02a812b067e0c6c0de8353081a074c09b849d0bd21ba406582e70d160b1c00586d4867f04dc10f431b86de04dc0d2412b861610340e9805506de0d440a281bd06a601541b78317093a04ac206805506b60d04073835701f6227418d833f0a46147c14f837086af08dc2834351843e127434982a70d750cfe293805e86530dbc09e81a48617128c1b781a504fe0a9c24e86c684ff127413f42a583b60a92115c22b0a0e03ea165c3f70df105de2138176847312741854221893a0b2a08bc427044101561948269065208e408b805486731ba412886d4852f0a5c2f442e9893a0ba219ac49d0be10ca6251832900a90cbe18d82f08653127418d8311064f0a9c34e431b845e090a008c0ad00210bae058864c822f02b4214898105d5015608b8055093a19ac15386708617129c3334117893a045c02a869104d70a9c3594117822e1274135805485df129c2f7426b825a0a9c0f2c4a70d8904b6253869a822f015424e8117026e17dc15385fc825704dc0e0840d064e17da08bc05505de127408b84fb027a177a08bc23d00aa0bbc117849d06360ca409382a7022e0d7432881e50d6e131c1858523058e04b4095826b0d5d0ca627d867a86370154177822f093a0704206831b064f10ec22e815108950c6e283867a835702c404481aa85df015424e82ef0623128c36342ef854e09fa165c4a30cd109fe251869c83cb177c0588650801b003405d403791be00da066c27f092d013e0cb804e8147028c05a80cc80ab01540d0409d86d6079202ac013013a0b1c29582cb093a09a434581d307fa1014080836b00a90b2e16582ee84d7026c07282b904d50b2e0558085047312743554171846a033c246409d862206840b8849d0dc20d0411e835d04d203541b880e50a3e148429184c9025a026c18d8357047204040e983fd04d61b5412886e9003e109404e426b86d609ac165832b01c60c3218dc5e906360a5e058865c82e305c40fac49d0c1102760878357052e1204160809d04e207d218fc46308ba054401e417186de05c40d24311893a19d2185c341062105c618d80ab026602140b881270ced05c6009830b093a0d0432e86e90162022406584cb02e2144418e8154863709a420681c10896109421080cf05110c460448170861712742f4412381961a02066c0cd024505be43c8923084a0b0201bc38302dd00ce01b8035023600ca14bc485052d066e00d821903350bc6253849d09461c42175c44d08960b041d2826b04e20f7a174c4a70c190b561e9801a84b70f9c1dc825a85870e9427142b984d61382151c38112a90a761dc838b00790a2624e868a84ff09fc24c849f0df109fe37d84a50df909a624e84a70df507ee35186a104a21a7a0eac32303a9075e11881d6829b07ec0a641b785660c02089c113096d066e0cd81b683eb007c0fa41e586560c3207ac1e511f903b607a80ed002d06e60cd81b8848b1274251860e8483129c24e870684430f34226405588ba033c0a8842d084609b40598055057a048c14c80cc843f127437842198822100c00d4217881e0aaa10ac49d0e11002e0e0840d087611740a8800b079a111a107c353003e0b7a0fdc3e912250276087897712f60a6404e41f586ae0b520f7c34f06ed07ae289850c838b146426b806c834b12e40d0c4a3093a1bf20c2c3bd0581018603084f2830707ac20f417b830605ea024c3ab07d2006a008c011009105be008820e81c700440714091802202420b3c01108f9002e008800a82af004410c40cd80220332074c01101d103be00880ee81af004406b403d802200f20a8c011038905360088150829700440ab40eb8022) (ReplayFast.packedGroup 6 0x2c43480a7126603ac0768057050e1b9406585e480af08d41d98056814f05640b183e112be04f2043c1d3014d0196218800b010e01920dcc83504f620da09ec28f037200aa07cc2510055023617d831d05f100ae015808d0da9029e48a80de811b00ac0ec802b03d617fc04686cd02a21b2c093867c811b00ac07c81eb0bfe0d940ff830f0d960d3c09e80a703ca06f4329808d098e148c25d809b0cfa0c7c0e041e5805607920ffc02b03de03e20f5c02b027203e2015c143001600aa09ec13d027e03e20f2c49b0da104be442827b1101044e49a800a814f029c0a185e0821305dc084410d821a125400581128123002c043812e805700ac0484193832622940c5419d83420672043c4a1092a021a032c49b00c903061a7800a817f02fc0604145869a0a4c0a241e3893617a20f0c6df092a1b82091c1230ba9076636984950da904de1e782d480e304e4038402b892a00aa05fc495017d01c609b807083a3126c30441c784e609bc18c416581ce1bc2092c165024906e6423828104f620f2056c237080606e200dc0ad0035028e36e8143014507160f588b883870a9c02141c1869e0932063c0c7021502c62e781430161069e11e824a83470d3449b4191832221dc083882e83230414081882682eb039c2fd4001843600040f4415f87ae06420aec4b512b9053647582a110cd052e1ed893f0845030e10383e480871a1c0a180c28017002c021412f80161c2a08fc00b0599044e00586be821b002c36040f980161b3a061c00b0d2903060058696817f002c34c40b18016174a053c00b0bd9028e00587048123002c37f408780161c32032c00b0e1d00ae0058700803305d40ae400382ba002c37a81390c0e002c37a801900061bbc18786e7021a1b4c0e085e700ca131c046802b0cb5019600586f50032000c377830f0dce043436986fd06ca148c25d809b04a21b7c1a6811f052624944a98937012209c420381a1022500ae03a81c28007002c37a81a3014e1bf436f80a300da002c03286f9021a1b4c07382f50dea00ac339826304c2097c11f83610b52134c26a84b10a860bdc23f82d105a6106c20e813f0582179c05a80b704fa09ec12a8253103e0dfc0438002814f002c37a80650df20d8417a810d014e097c1b3802b0a1e254c05886fd0836026c073812f09aa12b2053c6fd014707140d3406589361bf2026c46703b6057c05180ff044602fa00cc065009a006437340658016078437a404d8016013437786f50272039c303401980160b840e085e70dea0d9c02686ef0272181c065814b014e003c032877d0526006436f40a78016013437a813905c207042f380cb0296181c1b386ef014e1e543cb88750f32006436f834d05260aa419e80c10121029e00580cb0c0e1bd41b386ef129a03e43bf877b0efa030c00c82c50dbd019600780a710ea019415f414b9132052c441404d80161bd40a6810d0da6071c1a6800b009a1bd20e3c6e70387094436f414d801601ac37a4019868a0d8400c414b801e2532086c6fd021a0532084c14b02120742086c00b0dea0d9c0e18325117e19cc19183750272181c11e81c70dde0ae412c83fb0136039420d810d0dfa073e26a83630959071e00586f50696092c37341c380161bd409c86070c32063418986e70dde054437e41c1801604fc37a41a781ce069a0d5c3a510d5068e09c86068343120c242801a833f0ad41804071801601c20ccc851050223820cac633092a18c20bac4a1092a1bea0aec6fd029b126c37c414586ce0cf2099c4950c1104ae1fa83f30ca9045e22a824e815b007c0f1401385262622005c36f0026002c197812a8017004c00581168157081c0ff4013802602ac185401380260a22015c429005602b42964131811e0792085c343120d0296196810a80d30294034412d868a1122095c269095101560498054823f029c08f408f811e0662085c325029903361fc82ca816308fc11e867480fb148c2664013802601f405883a1065101f603e836f028a0fb400540b180160dbc05883ed019902c6085800b046a0dbc03e8243028901a6037817500d102a61e883d50035025e0ae84d9023501560cb8231072900de0ec882c8017025c153812d0162002c17a80fb012e00dc073836f024e02a201bc24500261004174400b801600dc02a80ab0255015612080378016015401b8401054e04b624e8310806f0154149836b05e212041aa80370226029c04884ce801704b40058131025a1b62098c055025b09a41d081a0806f0dac2408355006d047e1b588f481bb0ed420f40b180fa045c03e827f051202ae20080128147057c22c4097812e068203ec31b046a04dc03e8012812f09a411a82e3002501f6171826880eb025c10b407180860692031c07500e2005a021c07d026e18b4021813102b201f40888237087612a420681c106fa0cc4031845d055e006c1e780b90346113203ec0430262073c051807d0c49028e11b815904920374116821108ba242c10c80b907fe21c2042c3c1003501f609882a70145010e0e38131046a0b8c098804300fa0a9c327407d8cae010e055813100fa049c05884c70a7e148c09b82a7010a17e435884bb0136071c09882a7026e17e411f836308fe106c021812d0cd9010e20d8225032a070c02181aa815704c403e813d054e176a054c31708ee227a042c13100fa))) (q (ReplayFast.packedGroup 6 0x51c0db844b017d030e03988808177237403988ea816302c401580c280c301c409281330005007e09286f1001f12540014007800e02e403080ba800f0524003811901e20ef40c9819709e609dc007801e817705c40784061800e04e403080bb032e022a030c007016e03c40cb8060800f001c0ab814302aa05a409280ce800f001c05c810c832f064c0928079019d064e0aa8116831f0ee405f418d8182021a0c2c8e900e6236a09cc13905520cb40a14171816e05c2078c0f1030a01cc41d4185805603c20bfc3ab1231028e37280f9014505f6470807311ad002e0d1800a82e7245c00540eb81d6002a052c0a50015005e00b800a82e32474005407980f2002a0a2c145001505a60f7800a804b0094005406b80d6002a0b2c18d0015009e013800a829305240054115822a002a0b1c8690015057e1b2800a82b70c5400541598626002a0abc367001505561a5800a82970da40054135826a002a09dc13b0015050e1bb800a827f0dd40054139869a002a098c047000a0a8a097c373001504ae1de80be824b050c00540b380160d3426780b30a15047e42b802b11d5046609f800a822f1864005410d924a002a05fc3e1006e0f62005c10d017e002c15381a4817f002c05f40f580e620a2048c3611171014e029809081d70c4c30c40e181c203aa018c8d900e6239a011c031004503c6422808f119503b641b808f118103ae467808f109100de1e983a5074e00dc49a803702860062070c073005620fa06dc08f112902b605688d3011e213206cc8e700562152056c02b01590336001812b0cb20fd406680a2819f033c0f040c5818203140a18003069a0d2c24a83390dc1033e07c8003092a1ba2065c42b12c60f7c10281870ee1031615380c10349030e039884281632354047884e815b2104039884c815305540204093897a024a052c31300f102860b98068813b08a411380b0812314e4048408588a60212049c279023d024613c826680570a04015408f84fa00aa039c27b005501a603b815e80cb0cec0524063888a06aa02ec0c102e10006106800080830704005403f803a14c201ec91303e60b7a01bc0650121007e00f8036802f0ee41a781a906e60c541ec844505be083c17280f0802b110c021401180e601bc00b4009802a036a003c199052200aa002c481018200440038093000a00b401e800900e602ec005836702b606d41bb806300ba1044056813f10d2064c01f813d01be0f44067403d846e00ce060848c8013002400581430c3a00440028237007a05f40058093028621a40b181b10186188409281ba8013004404980330176002c002802d0286030409e861d02c6010406180ad04da0022019c0110016050c019861c80c705fc0cf82e5022d015624d81650c110106240802b000a001c01f813d033203640bf819f0a1100f60498055121a065c0b483368023002c1b380c106ee004402080bb007a002c18a8143027201dc18980b4807b004402080bb001621a40608237007a0b0c24681d908a2022c0a5403d80160d9c0608377007a0176093800b10d2050c02bc069008500f60608237001600440208913082200ac05d821d0286023c09f84810632028401e80df00c6037c02e403d80ae004410e80c109020104005831901420ccc11b848d12261044201802b06ce050c09f817108ba09c401e80e3061a24cc09781e30936032c3744057818201040058319046e244c2088403091a21a4021817108ba09c401e80e300ad018e02d82b301ea005a02ec123025d010605b81310022087406082370902010409e817f05b60b7416c805d04da0864489405d80560c640cc40418082017405b800b00c60ef404e8119005602a40dc82810a5d02a62218439109609f4468409d8016029c04e812700c60e241c5813902860c6405480b58c5617cc31981510c51029e070800a813b0104005814300d3126c345406380220b0c00580b7026204e410e8869018208dc240819b07b20e4416e811902fe0a3418a81710016050c34086830bea0544345405d816e04c4008821d00160d9c060823709020aec15b813d067a0b0c1dc82dd0335010600580b70286030411b89130822100c0058869008605c4317815900820f440c9401f820604144124011818208dc48980110822100c0058367027e030411b8377091a02e405a82ed01be24cc0b8845d037a029c01e827101c60272008c1af035a100c00583670286030411b8377017202d400f8011031a0c3c093815700ba0ee40c2405d827a032402e4011846e03042468011046e23340ee81e88023002c09c8237018212341b383770822100c434821902e2115422b80c500220c4c0ec83050279004622a8457018a0fc4010800b028608dc240831901f600440d9805d831e187200fc0c1001602d405c8237091a1044201808f10d2017403180eb003e01a2075c27501d60b02034c403046e030424680ed001604e41b38377082221a40e388cd058204f41ed8951009e03ec03440ed80160d9c060837708ca05c418c81c701d9018e031827303b204f207ac03d0582229c07a41d9853a11420a5c3b9058100462088403001621a4141814b06560b040548457018a03ec008825a837b09b4076c42301d70ee409e40a786ee1234176831880c7018c08c40578016050c047813f06ca015c04ec09d061a0b6c09840578056) (q (ReplayFast.packedGroup 6 0x228c082801110ad004e0088857020e22344b4814c802302e40a64003803a125424d80030cee1aa435380a50742049c0fd400382be007424d80030086006424080c102e608d41f8801108e2019401082ff0285004606080eb024e05cc0608481002223c440780bb05fa004c0514011825602fc09880b30161000e00e849500d6000c30e86810d120294008801f081603e433f401f8182074c48985d5044602ac25580e501e6131c03e85f48023029403c80c100d611bc238830301ee074c01e808702460042001c01d092a007c2388002803f01ac00f81950c5202941d080f90c4d007e00e8495005a0f3c001c0a900050076355868b0c66002c00f8023003a01ac015803102b200bc477403180d6057c062814306060614017c17f089d00ae035815f07ae0974062814306060c1c07a8189030e060a00ec6ab0d1618cc005801f004601ac374815f005600b41eb8037018a06840a1801d016201640c480cb040200d408c8932803b07c417e89930426051407c801c805b23c44078811027e056405d81b7089900ae1e784b511f1008e03586e9014a0e8407c86e0803f0064020845d02e60eac24480c102be050c075801f060611c4071806507dd007e37d801f02f2080c05f8082803f080418280bb0162063c29e400b8d561a2c0ed86330de2008c005809f0cea146426b807109fe1822005c0230a32135c28a853b09da1324355868b03b618cc015838b0722017400c86fd0016117c0ef80d702a607dc0fc85e9003e1974034834902da047407680051189002e37886330d561ba4005810b07ae01a403b80a1020e060442b402b80e21824378802b003205cc0208489024e0eac374812d0bd2043c16780e503b624c427f807b013619d411d8157009e03bc0ce8921008d00ae03886090de2076c01586e9059e04b42f48233005a02a449884ff013605dc33a402d8dd21bf406380d280571bc409386fd023217a427f805f02520d2433a823b0136013408440238de21aac34586330046006437d8481018205cc020848908ba049c374802b0222052c0e48029092601fc02480e902f2025a015c1d100aa0242014c24701ba06fa011c6f1005200ac073802280571bc4319808d000a0f5c45188a108a614041da83b100a6224a014c6f101ca023400281650dd222e41b0802380e2182200ac1c5025900361f3800c800304f4059818502fa0c6417680c30206036c0be831900e204940c280f101f6000402b8005089e11340e583ab010a2372000c17d05ca0bb409e806f017200b4092812f02aa049c057846700020cf40f38031089e0332002c02f04be04f4047807304be00bc067800b01aa055400a803b0896008c002802b005201d40ea8901064202540b5845f026d00ee017825f0016035403980150e4a00dc1e781a102aa111401d82f3066603f201dc00b000e04bc158804908a602c2011c3a300160b84028844b00460a6c0024015805e097c0038015001500be12f80b3005e1094005800504be02ec2808184805f097c29e402b888a0aac002401f813a000a00ec12503c1004601b80c2801b0eac042400b8632001a002c00b000a106c092801f00c201b4345400b8016064c06880110326002c06a815b0232007406482bb09e621c400640118772035401b81a1025e01bc0c480b9016e0044016802b023603fc040845f07d604da015c15b0532053a00ec15b0056005617680ac8017064c06a811900e20014031801d001600fc0228121129a0bb4025800c80170014031819302b6035403880fb024a0ee400581d7002a014400181e107f2125432e401583b6262c09980e0801700140928003092a1a2a002c3b9018200142788115002a02a4489820b0016005c00383d70c39002e005800509e2030400a83b9015200bc08b400b800a13c406080151226082c102820703a6044c1dc80a901b2045424080eb00f201ac1ef818d007a114c00581f1012600ec132400b8016061c0fe86768017002c091810c802b001427883b9017e029c0b980148073074430240098072002404c406d847e073c03641399226044c45b80aa826722dc06540f5827a03d40ae80ac81eb04f401b80ad123202c2054c0a902e500ae015810502060994039882081b704cc44d402b8056036c415402b805603d2099c073112d0436411808f10fd03f60ab82bc8187030c44240f181aa0c62076c1db019214cc20f40cf819e03b206ac1250c3a049c0ca405b80b60352070c1ed01fe08c407e405980b205ec1df80ca81b303040d440d58116216c226400b8076005400580510232037c039802b053e0354410403b827e24dc00a83bd017e112c15d8319027e049406c8429007612bc0b7803707ba059c0db403b86320ef402880e112ba05840c5803b036d0386089829f03c1036600a82730631033e039802b1069024e02d81b710b500be18c8015802a00bc021843f02b6046406f8125087a048c43d402f824a00ba00ac125005e049400a8018805f13d430e4015819e13d4089815b031a01c4002809302b2064400e816b005e221c00a887c819f045430e409380ee049430e402f820e20e442480511066110c017809309b9014607080d9019e0144078813f10a503c60678051005604fc47140cf8e6600ac3fc4051819e13cc0a3811702ae0ef405f81c708960acc19e82d708e60142067c117077a) (ReplayFast.packedGroup 4 0x81250005000600380050002007424d86a6800f00040028019000e007402186ed06be049c02086e508ba00240a8803880131bb409a802900261792003c0050936002a002c001000a070c250849b09f60c9a002c0050d8a010c35c8141092a0d7c361813b024e05d400a86b4800b126c25086bb0cf61b1c1f6813b024e19c42fe81a70d6d0006003800f00020454013800d116e1132000c0c10022000400b811702b60014229881708990016080804101be048c44540018182045c002847702c6030418c80f1024e19fc32480010202044c01985d507fa0ab404488db10c604dc00482568003140445b83c70001004620580bd08a6205c45b8446800f003c0928011000e0072008c6210cee0e8405486a1079e0042009c0e50029003e092800f0039001e00383a1017a0734171861d0d0617541038205041202ac1af81fd01ca05e400a868108c2006c2108294800f001c008867f0db2189c09380a90dae05e40a88771048e1802003c017002603640608007063203c41e7801b07fa04e413b80b0802f0f5c1e680a90c39004e060801300ce050c003814b07ae02d2009c08b01b2049c30e83d7079e0014003801b0fda005c0fa401191e204bc00880250002016c08f40118026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15536 : (runProg 6 (evenMask 217) (s15536,get4 s15536 0) p15536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h34 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u58 := (R u64 (R u60 (R u28 Z3065 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s15536 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6632 u44 44) u52 52),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1410 u92 92),Z2768,(R Z5259 u32 32)⟩,⟨⟨Z244,(R Z7259 u52 52),Z244,Z244⟩,(R u34 Z1831 34),(R u109 (R u93 Z3141 93) 109),(R (R Z5601 u26 26) u32 32)⟩,⟨(R u12 Z567 12),Z2220,Z3645,(R Z5782 u127 127)⟩,⟨Z988,(R u113 Z2506 113),Z4388,(R Z6210 u52 52)⟩⟩,⟨⟨⟨Z35,Z6755,Z35,Z35⟩,(R u93 Z1499 93),(R u103 Z2816 103),(R (R (R Z5352 u20 20) u27 27) u32 32)⟩,⟨⟨(R u72 Z328 72),(R (R Z7385 u52 52) u58 58),(R u72 Z328 72),(R u72 Z328 72)⟩,(R u34 Z1937 34),(R u64 (R u60 Z3275 60) 64),(R (R Z5654 u27 27) u32 32)⟩,⟨(R u80 Z708 80),(R u109 Z2313 109),Z3759,Z5994⟩,⟨Z1095,(R u49 Z2529 49),(R Z4528 u32 32),Z6350⟩⟩,⟨⟨⟨Z88,(R Z6853 u58 58),Z88,Z88⟩,(R u93 Z1580 93),Z2856,(R Z5386 u20 20)⟩,⟨⟨(R u65 Z441 65),(R (R Z7652 u88 88) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u103 Z2026 103) u104 104),Z3378,(R (R Z5701 u27 27) u127 127)⟩,⟨(R u80 Z819 80),(R u45 Z2331 45),Z3881,Z6046⟩,⟨Z1155,(R u113 Z2612 113),Z4702,Z6434⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7002 u44 44),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1773,Z2989,Z5471⟩,⟨⟨(R Z509 u76 76),(R (R (R Z7797 u44 44) u52 52) u104 104),(R Z509 u76 76),(R Z509 u76 76)⟩,Z2136,Z3498,(R (R Z5724 u32 32) u127 127)⟩,⟨Z925,(R u45 Z2395 45),(R Z4306 u20 20),Z6118⟩,⟨(R u93 Z1292 93),(R Z2679 u124 124),(R Z5138 u32 32),(R Z6580 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6658 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1486 93),Z2773,(R (R Z5267 u32 32) u127 127)⟩,⟨⟨Z267,(R (R Z7275 u44 44) u58 58),Z267,Z267⟩,Z1864,Z3202,(R (R Z5606 u26 26) u32 32)⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z2235,Z3690,(R Z5862 u127 127)⟩,⟨Z1031,(R u113 Z2511 113),(R Z4452 u26 26),Z6218⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6770,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 Z1510 29),(R u103 Z2823 103),(R (R Z5366 u20 20) u32 32)⟩,⟨⟨(R u72 Z334 72),(R (R Z7504 u88 88) u104 104),(R u72 Z334 72),(R u72 Z334 72)⟩,(R (R Z1972 u98 98) u104 104),Z3318,(R (R Z5661 u27 27) u32 32)⟩,⟨(R Z746 u16 16),(R u109 Z2317 109),Z3813,(R Z6002 u44 44)⟩,⟨Z1114,(R u113 Z2552 113),(R Z4545 u32 32),(R Z6374 u44 44)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6858 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R Z2889 u88 88) u104 104),(R (R Z5432 u26 26) u32 32)⟩,⟨⟨Z466,(R (R Z7680 u59 59) u88 88),Z466,Z466⟩,Z2044,Z3452,(R Z5708 u32 32)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2339 45),(R Z4148 u32 32),Z6068⟩,⟨Z1193,(R u113 Z2616 113),(R Z4730 u127 127),(R (R Z6466 u44 44) u88 88)⟩⟩,⟨⟨⟨Z139,(R Z7029 u59 59),Z139,Z139⟩,(R Z1789 u33 33),(R Z2993 u124 124),(R Z5508 u127 127)⟩,⟨⟨Z550,(R (R (R Z7805 u52 52) u58 58) u104 104),Z550,Z550⟩,Z2174,Z3506,(R (R Z5737 u32 32) u127 127)⟩,⟨Z933,(R u109 Z2412 109),Z4314,(R Z6146 u52 52)⟩,⟨(R Z1354 u92 92),(R u113 Z2713 113),(R (R Z5147 u32 32) u127 127),Z6588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6668 u52 52) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1490 93),Z2778,(R Z5313 u20 20)⟩,⟨⟨(R u72 Z277 72),(R Z7312 u104 104),(R u72 Z277 72),(R u72 Z277 72)⟩,(R (R Z1870 u98 98) u104 104),(R Z3208 u128 128),(R (R Z5624 u26 26) u127 127)⟩,⟨(R u109 (R u93 Z660 93) 109),Z2270,Z3710,(R Z5871 u127 127)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2515 113),(R Z4476 u27 27),Z6242⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z6798 u104 104),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,(R u93 Z1531 93),Z2840,(R (R Z5371 u20 20) u32 32)⟩,⟨⟨(R u103 Z345 103),(R (R Z7539 u44 44) u104 104),(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1976 u98 98) u104 104),Z3333,(R Z5675 u27 27)⟩,⟨Z776,(R u109 Z2321 109),Z3830,Z6010⟩,⟨(R Z1142 u88 88),Z2575,(R (R Z4552 u32 32) u127 127),(R Z6402 u88 88)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6863 u44 44) u52 52),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u34 Z1723 34),Z2893,(R (R Z5453 u27 27) u127 127)⟩,⟨⟨Z495,(R Z7772 u104 104),Z495,Z495⟩,(R u45 Z2095 45),Z3462,(R Z5713 u32 32)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2360 109),(R Z4212 u32 32),(R Z6080 u52 52)⟩,⟨(R Z1198 u88 88),Z2664,Z5093,(R Z6478 u88 88)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z7165 u59 59),(R u72 Z174 72),(R u72 Z174 72)⟩,(R u103 Z1808 103),Z3045,(R (R Z5531 u27 27) u127 127)⟩,⟨⟨Z556,(R (R (R Z7821 u44 44) u52 52) u59 59),Z556,Z556⟩,(R Z2184 u98 98),Z3550,(R (R Z5742 u32 32) u127 127)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z2457 u16 16) u44 44),Z4332,Z6156⟩,⟨(R Z1359 u92 92),Z2734,(R Z5192 u127 127),(R (R Z6602 u44 44) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6684 u59 59),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1494 93),Z2785,(R Z5330 u20 20)⟩,⟨⟨Z298,(R (R Z7370 u44 44) u104 104),Z298,Z298⟩,(R u109 (R u103 Z1912 103) 109),(R u64 Z3267 64),(R (R Z5646 u26 26) u127 127)⟩,⟨(R Z693 u16 16),(R (R Z2292 u76 76) u124 124),Z3724,Z5974⟩,⟨(R u93 Z1076 93),(R u113 Z2519 113),(R (R Z4510 u27 27) u127 127),(R Z6268 u44 44)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6824 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1536 93),(R u64 Z2849 64),(R Z5378 u20 20)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z7559 u59 59),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R u103 Z2021 103),Z3357,(R Z5694 u27 27)⟩,⟨(R u80 (R u72 Z812 72) 80),(R u109 Z2325 109),Z3868,(R Z6024 u59 59)⟩,⟨Z1146,(R u113 Z2602 113),(R Z4588 u127 127),(R Z6424 u44 44)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6876 u59 59),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u34 (R Z1735 u33 33) 34),Z2942,(R Z5460 u32 32)⟩,⟨⟨Z505,(R Z7782 u52 52),Z505,Z505⟩,(R u109 Z2116 109),Z3488,(R Z5719 u32 32)⟩,⟨Z920,(R u45 Z2383 45),(R Z4276 u20 20),(R Z6092 u58 58)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z2675 u124 124),(R (R Z5126 u26 26) u127 127),(R Z6570 u104 104)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z7207 u104 104),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1818,(R (R Z3050 u124 124) u127 127),(R (R Z5593 u26 26) u27 27)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z7840 u52 52) u58 58) u59 59),(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z2213 u44 44) u59 59),Z3635,(R Z5748 u32 32)⟩,⟨Z971,(R u49 Z2490 49),(R Z4368 u127 127),(R Z6204 u104 104)⟩,⟨Z1406,Z2754,(R Z5253 u27 27),(R Z6612 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z6638 u44 44),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,(R Z1411 u92 92),Z2769,(R Z5263 u32 32)⟩,⟨⟨Z247,(R (R Z7265 u44 44) u104 104),Z247,Z247⟩,Z1852,(R u109 (R u93 Z3150 93) 109),(R (R Z5602 u26 26) u32 32)⟩,⟨(R u28 (R u12 Z568 12) 28),Z2223,Z3649,Z5797⟩,⟨Z1018,(R u113 Z2507 113),Z4408,(R Z6212 u52 52)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6756 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1500,Z2817,(R (R Z5353 u20 20) u27 27)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z7386 u52 52) u59 59),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,Z1940,(R u64 (R u60 Z3276 60) 64),(R (R Z5656 u27 27) u32 32)⟩,⟨Z722,(R u109 Z2314 109),Z3763,Z5996⟩,⟨Z1107,(R u49 (R u34 Z2532 34) 49),(R Z4534 u32 32),(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6854 u59 59),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1581 93),(R u64 Z2860 64),(R Z5388 u20 20)⟩,⟨⟨(R u65 Z447 65),(R (R Z7653 u44 44) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u103 Z2027 103) u104 104),Z3385,(R Z5703 u27 27)⟩,⟨(R u80 (R u72 Z823 72) 80),(R u45 Z2335 45),Z3885,Z6050⟩,⟨Z1158,(R u113 Z2613 113),(R Z4706 u127 127),(R Z6444 u59 59)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7006 u58 58),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1774,Z2990,(R Z5472 u127 127)⟩,⟨⟨(R Z511 u76 76),(R (R Z7798 u44 44) u104 104),(R Z511 u76 76),(R Z511 u76 76)⟩,(R (R Z2159 u44 44) u58 58),Z3500,(R Z5733 u32 32)⟩,⟨Z926,(R u45 Z2398 45),(R Z4308 u20 20),(R Z6122 u88 88)⟩,⟨(R u93 Z1293 93),(R Z2680 u124 124),(R Z5143 u32 32),Z6582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6660 u52 52),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1487 93),Z2774,(R Z5302 u127 127)⟩,⟨⟨(R Z269 u8 8),(R (R Z7280 u52 52) u58 58),(R Z269 u8 8),(R Z269 u8 8)⟩,(R (R Z1865 u98 98) u104 104),(R Z3205 u128 128),(R (R (R Z5607 u26 26) u32 32) u127 127)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2237,Z3691,Z5864⟩,⟨(R (R Z1036 u88 88) u92 92),(R u113 Z2512 113),(R Z4462 u26 26),(R Z6224 u58 58)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6771 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1527 93),(R u103 Z2829 103),(R (R Z5367 u20 20) u32 32)⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z7509 u58 58) u88 88),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,(R (R Z1973 u98 98) u104 104),Z3319,(R (R (R Z5662 u27 27) u32 32) u127 127)⟩,⟨(R Z747 u16 16),(R u109 Z2318 109),Z3816,(R Z6004 u44 44)⟩,⟨Z1119,(R u113 Z2553 113),(R Z4546 u32 32),(R Z6378 u52 52)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6859 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z5434 u26 26)⟩,⟨⟨(R u12 Z472 12),(R (R Z7769 u44 44) u104 104),(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R Z2053 u8 8) u39 39),Z3454,(R Z5710 u32 32)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2356 109),Z4152,(R Z6070 u104 104)⟩,⟨(R Z1195 u88 88),(R u113 Z2617 113),(R Z4732 u127 127),(R (R Z6470 u52 52) u88 88)⟩⟩,⟨⟨⟨Z141,(R Z7087 u104 104),Z141,Z141⟩,(R u103 Z1796 103),(R Z2994 u124 124),(R (R Z5520 u26 26) u127 127)⟩,⟨⟨Z551,(R (R (R Z7806 u52 52) u59 59) u104 104),Z551,Z551⟩,Z2175,Z3531,(R Z5738 u32 32)⟩,⟨Z934,(R u109 (R u103 Z2419 103) 109),Z4316,(R Z6148 u52 52)⟩,⟨(R Z1355 u92 92),(R u113 Z2719 113),Z5148,(R Z6590 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6674,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1491 93),Z2781,(R (R Z5316 u20 20) u32 32)⟩,⟨⟨(R u72 Z285 72),(R Z7326 u52 52),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u109 (R u103 Z1899 103) 109),(R Z3237 u59 59),(R (R Z5642 u26 26) u127 127)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2273,Z3716,Z5954⟩,⟨(R (R Z1041 u88 88) u92 92),(R u113 Z2516 113),(R Z4494 u27 27),(R Z6246 u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6801,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1532 93),Z2843,(R (R (R Z5372 u20 20) u32 32) u127 127)⟩,⟨⟨(R u72 Z380 72),(R (R Z7540 u52 52) u104 104),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u103 Z2015 103),Z3351,(R (R Z5679 u27 27) u127 127)⟩,⟨(R u80 (R u72 Z805 72) 80),(R u109 Z2322 109),Z3854,Z6012⟩,⟨(R Z1143 u88 88),(R u49 Z2587 49),Z4553,Z6414⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6864 u44 44),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u34 Z1724 34),(R u113 Z2921 113),(R Z5454 u32 32)⟩,⟨⟨Z502,(R (R Z7773 u58 58) u104 104),Z502,Z502⟩,(R u45 Z2096 45),Z3463,(R Z5715 u32 32)⟩,⟨Z883,(R u109 Z2361 109),Z4216,Z6082⟩,⟨(R Z1199 u88 88),Z2667,Z5097,(R (R Z6482 u58 58) u88 88)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z7180 u104 104),(R u72 Z179 72),(R u72 Z179 72)⟩,(R u103 Z1809 103),(R (R Z3046 u124 124) u127 127),(R Z5540 u32 32)⟩,⟨⟨Z557,(R (R Z7825 u44 44) u59 59),Z557,Z557⟩,(R Z2187 u98 98),Z3613,(R Z5743 u32 32)⟩,⟨Z967,(R u80 Z2468 80),Z4334,Z6182⟩,⟨Z1400,Z2748,(R (R Z5197 u20 20) u32 32),(R (R Z6606 u52 52) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6690 u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1495 93),Z2787,(R Z5331 u20 20)⟩,⟨⟨Z300,(R (R Z7371 u52 52) u104 104),Z300,Z300⟩,Z1924,(R u64 (R u60 Z3269 60) 64),(R (R Z5649 u26 26) u127 127)⟩,⟨(R Z694 u16 16),(R (R Z2293 u76 76) u124 124),Z3733,Z5978⟩,⟨(R u93 Z1077 93),(R u113 Z2521 113),(R (R Z4512 u27 27) u127 127),(R Z6272 u52 52)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6849 u44 44),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1553,Z2850,(R Z5380 u20 20)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z7598 u44 44),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,(R u103 Z2022 103),Z3359,(R (R Z5697 u27 27) u127 127)⟩,⟨(R u80 Z813 80),(R u109 Z2326 109),Z3874,Z6030⟩,⟨(R Z1147 u88 88),(R u113 Z2603 113),Z4608,(R Z6426 u52 52)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6951 u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u34 (R Z1736 u33 33) 34),Z2978,(R Z5462 u32 32)⟩,⟨⟨(R Z506 u76 76),(R (R Z7784 u52 52) u58 58),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u109 Z2122 109),Z3489,(R Z5720 u32 32)⟩,⟨Z921,(R u45 Z2385 45),(R Z4280 u20 20),(R Z6094 u59 59)⟩,⟨(R u93 Z1281 93),(R Z2676 u124 124),(R Z5133 u27 27),(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7230 u88 88) u104 104),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u34 Z1819 34),(R Z3051 u127 127),(R (R (R Z5597 u26 26) u27 27) u127 127)⟩,⟨⟨(R Z561 u76 76),(R Z7844 u59 59),(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z2214 u44 44) u59 59),Z3639,(R (R Z5749 u32 32) u127 127)⟩,⟨Z979,(R u49 Z2491 49),(R Z4378 u32 32),(R Z6206 u44 44)⟩,⟨(R Z1407 u92 92),Z2757,(R Z5254 u27 27),(R Z6614 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6654 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1484 93),Z2771,(R Z5264 u32 32)⟩,⟨⟨Z255,(R (R Z7266 u52 52) u104 104),Z255,Z255⟩,Z1853,(R u109 (R u93 Z3151 93) 109),(R (R Z5603 u26 26) u32 32)⟩,⟨(R u28 (R u12 Z573 12) 28),Z2224,Z3651,Z5807⟩,⟨Z1019,(R u113 Z2509 113),(R (R Z4426 u26 26) u32 32),Z6214⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6757 u44 44),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1508 29),(R u103 Z2819 103),(R (R Z5358 u20 20) u27 27)⟩,⟨⟨(R u72 Z332 72),(R Z7390 u59 59),(R u72 Z332 72),(R u72 Z332 72)⟩,(R u34 Z1943 34),(R u64 Z3278 64),(R (R Z5658 u27 27) u32 32)⟩,⟨Z724,(R u109 Z2315 109),Z3765,(R Z5998 u104 104)⟩,⟨Z1108,(R u113 Z2549 113),(R Z4536 u32 32),Z6366⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6856 u44 44) u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1590 93),Z2867,(R (R Z5389 u20 20) u127 127)⟩,⟨⟨Z455,(R (R Z7657 u58 58) u88 88),Z455,Z455⟩,(R (R u103 Z2028 103) u104 104),Z3434,(R (R Z5704 u27 27) u127 127)⟩,⟨(R u80 (R Z826 u76 76) 80),(R u45 Z2336 45),Z4134,(R Z6054 u88 88)⟩,⟨Z1167,(R u113 Z2614 113),Z4716,(R Z6458 u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7010 u52 52) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1787 u33 33) u39 39),Z2991,Z5477⟩,⟨⟨Z512,(R (R Z7799 u44 44) u104 104),Z512,Z512⟩,Z2165,Z3501,(R Z5734 u32 32)⟩,⟨Z927,(R u109 Z2409 109),(R (R Z4310 u20 20) u127 127),Z6134⟩,⟨(R u93 Z1299 93),(R u49 Z2682 49),(R Z5144 u32 32),Z6584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6664 u52 52) u58 58),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1488 93),Z2775,(R Z5309 u127 127)⟩,⟨⟨(R Z270 u8 8),(R (R Z7281 u52 52) u59 59),(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R Z1866 u98 98) u104 104),(R Z3206 u128 128),(R Z5608 u26 26)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2241,Z3707,(R Z5865 u127 127)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u113 Z2513 113),(R (R Z4468 u26 26) u127 127),(R Z6228 u59 59)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6772 u44 44),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u93 Z1528 93),(R u103 Z2832 103),(R (R Z5368 u20 20) u32 32)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z7531 u104 104),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,(R Z1974 u104 104),Z3320,(R Z5668 u27 27)⟩,⟨(R Z748 u16 16),(R u109 Z2319 109),Z3818,(R Z6006 u52 52)⟩,⟨Z1131,(R u113 Z2555 113),(R Z4548 u32 32),Z6382⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6860 u58 58) u104 104),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u113 (R u65 Z1704 65) 113),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z5442 u26 26) u127 127)⟩,⟨⟨Z491,(R (R Z7770 u52 52) u104 104),Z491,Z491⟩,(R (R Z2055 u8 8) u39 39),Z3455,(R Z5711 u32 32)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2357 109),(R Z4188 u127 127),(R Z6074 u44 44)⟩,⟨(R Z1196 u88 88),Z2660,(R Z5079 u20 20),(R (R Z6472 u52 52) u88 88)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z7138 u44 44),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u103 Z1797 103),(R Z2996 u124 124),(R Z5527 u27 27)⟩,⟨⟨Z554,(R (R Z7810 u59 59) u104 104),Z554,Z554⟩,Z2178,Z3545,(R Z5739 u32 32)⟩,⟨(R (R Z957 u20 20) u27 27),(R u109 (R u103 Z2423 103) 109),(R Z4318 u26 26),Z6150⟩,⟨(R Z1356 u92 92),(R u113 Z2720 113),Z5152,(R Z6594 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6680 u58 58),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1492 93),Z2782,(R Z5318 u20 20)⟩,⟨⟨(R u72 Z286 72),(R Z7362 u104 104),(R u72 Z286 72),(R u72 Z286 72)⟩,(R u109 Z1905 109),(R u64 (R u60 Z3265 60) 64),(R Z5643 u26 26)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2279,Z3718,Z5958⟩,⟨(R u29 Z1044 29),(R u113 Z2517 113),(R Z4496 u27 27),(R Z6266 u44 44)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6820 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1533 93),Z2844,(R Z5373 u20 20)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z7541 u104 104),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u103 Z2016 103),Z3352,(R Z5689 u27 27)⟩,⟨(R u80 Z807 80),(R u109 Z2323 109),Z3861,Z6014⟩,⟨(R Z1144 u88 88),(R u49 Z2588 49),Z4556,(R Z6418 u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6869 u52 52),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u34 Z1725 34),(R u113 Z2927 113),(R Z5455 u32 32)⟩,⟨⟨Z503,(R (R Z7774 u59 59) u104 104),Z503,Z503⟩,(R u109 Z2110 109),Z3465,(R (R Z5716 u32 32) u127 127)⟩,⟨(R Z906 u20 20),(R u109 Z2363 109),(R Z4256 u20 20),Z6086⟩,⟨(R (R Z1224 u8 8) u20 20),Z2670,(R (R Z5116 u26 26) u32 32),(R (R Z6486 u59 59) u88 88)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z7181 u44 44),(R u72 Z180 72),(R u72 Z180 72)⟩,(R u103 Z1810 103),(R (R Z3047 u124 124) u127 127),(R (R Z5541 u32 32) u127 127)⟩,⟨⟨Z558,(R (R Z7835 u52 52) u59 59),Z558,Z558⟩,Z2189,Z3620,(R Z5745 u32 32)⟩,⟨Z968,(R u80 Z2474 80),Z4336,(R Z6186 u88 88)⟩,⟨Z1403,Z2749,(R (R Z5236 u26 26) u32 32),(R (R Z6608 u52 52) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6696 u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1496 93),Z2802,(R (R (R Z5341 u20 20) u26 26) u32 32)⟩,⟨⟨(R Z321 u8 8),(R Z7378 u44 44),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u34 Z1925 34),(R u64 (R u60 Z3270 60) 64),(R (R Z5652 u26 26) u127 127)⟩,⟨(R Z695 u16 16),(R u45 Z2302 45),Z3756,Z5980⟩,⟨(R u93 Z1083 93),Z2522,(R Z4514 u32 32),Z6274⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6850 u52 52),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1567 29),(R u64 Z2854 64),(R (R Z5381 u20 20) u127 127)⟩,⟨⟨Z406,(R (R Z7605 u44 44) u104 104),Z406,Z406⟩,(R (R u103 Z2024 103) u104 104),Z3373,(R Z5698 u27 27)⟩,⟨(R u80 (R u72 Z817 72) 80),(R u109 Z2328 109),Z3875,Z6036⟩,⟨Z1148,(R u113 Z2604 113),Z4616,(R Z6428 u52 52)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6956 u58 58),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u34 (R Z1737 u33 33) 34),Z2979,(R (R Z5463 u32 32) u127 127)⟩,⟨⟨(R Z507 u76 76),(R (R Z7785 u52 52) u59 59),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u109 Z2128 109),Z3491,(R Z5721 u32 32)⟩,⟨Z923,(R u45 Z2386 45),(R Z4294 u20 20),(R Z6096 u59 59)⟩,⟨(R u93 Z1286 93),Z2677,(R Z5134 u27 27),(R Z6576 u44 44)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7233 u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u34 Z1822 34),(R u45 (R u29 Z3115 29) 45),(R (R Z5598 u26 26) u32 32)⟩,⟨⟨(R Z562 u76 76),(R (R Z7846 u58 58) u59 59),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2217,Z3641,(R (R Z5752 u32 32) u127 127)⟩,⟨Z985,(R u49 Z2494 49),Z4384,(R Z6207 u44 44)⟩,⟨(R Z1408 u92 92),Z2762,(R (R Z5257 u27 27) u127 127),(R (R Z6620 u58 58) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6656 u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1485 93),Z2772,(R Z5266 u32 32)⟩,⟨⟨Z256,(R Z7267 u104 104),Z256,Z256⟩,Z1854,(R Z3183 u58 58),(R (R Z5604 u26 26) u32 32)⟩,⟨(R u28 (R u12 Z579 12) 28),Z2225,Z3689,(R Z5859 u127 127)⟩,⟨Z1025,(R u113 Z2510 113),(R Z4450 u26 26),Z6216⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6759,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u29 Z1509 29),Z2820,(R (R Z5364 u20 20) u32 32)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z7493 u104 104),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,(R (R Z1971 u98 98) u104 104),(R u64 (R u60 Z3281 60) 64),(R (R Z5659 u27 27) u32 32)⟩,⟨(R Z745 u16 16),(R u109 Z2316 109),Z3773,(R Z6000 u104 104)⟩,⟨Z1111,(R u113 Z2550 113),(R Z4538 u32 32),Z6368⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6857 u52 52) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1591 93),(R (R Z2887 u104 104) u128 128),Z5422⟩,⟨⟨Z459,(R (R (R Z7660 u44 44) u88 88) u104 104),Z459,Z459⟩,Z2041,Z3451,(R (R Z5707 u27 27) u127 127)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2338 45),Z4136,Z6066⟩,⟨Z1190,(R u113 Z2615 113),(R Z4720 u127 127),(R (R Z6462 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7025 u52 52) u59 59),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1788 u33 33) u39 39),Z2992,(R Z5505 u127 127)⟩,⟨⟨(R u12 Z519 12),(R (R Z7803 u52 52) u104 104),(R u12 Z519 12),(R u12 Z519 12)⟩,Z2166,Z3505,(R Z5736 u32 32)⟩,⟨Z932,(R u109 (R u103 Z2410 103) 109),(R (R Z4312 u20 20) u127 127),(R Z6138 u104 104)⟩,⟨Z1353,(R u113 Z2708 113),(R Z5146 u32 32),Z6586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6666 u52 52) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1489 93),Z2776,(R Z5312 u127 127)⟩,⟨⟨(R u72 Z276 72),(R Z7285 u59 59),(R u72 Z276 72),(R u72 Z276 72)⟩,(R (R Z1867 u98 98) u104 104),(R Z3207 u128 128),(R Z5618 u26 26)⟩,⟨(R u109 (R u93 Z654 93) 109),Z2269,Z3708,(R Z5868 u127 127)⟩,⟨(R Z1038 u88 88),(R u113 Z2514 113),(R (R Z4470 u27 27) u32 32),Z6238⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6774,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u93 Z1530 93),(R Z2835 u127 127),(R (R Z5369 u20 20) u32 32)⟩,⟨⟨(R u103 Z341 103),(R Z7532 u44 44),(R u103 Z341 103),(R u103 Z341 103)⟩,(R Z1975 u98 98),Z3325,(R (R Z5671 u27 27) u127 127)⟩,⟨Z750,(R u109 Z2320 109),Z3825,(R Z6008 u52 52)⟩,⟨Z1140,(R u113 Z2557 113),(R (R Z4550 u32 32) u127 127),Z6386⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6861 u59 59) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u113 (R u65 Z1705 65) 113),(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z5449 u27 27)⟩,⟨⟨Z492,(R Z7771 u104 104),Z492,Z492⟩,(R u45 Z2084 45),Z3460,(R Z5712 u32 32)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2358 109),(R Z4210 u32 32),(R Z6078 u52 52)⟩,⟨(R Z1197 u88 88),Z2661,(R Z5091 u32 32),(R Z6474 u88 88)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z7145 u44 44) u104 104),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u103 Z1798 103),Z3041,(R Z5530 u27 27)⟩,⟨⟨Z555,(R (R (R Z7820 u44 44) u52 52) u58 58),Z555,Z555⟩,(R Z2183 u98 98),Z3547,(R Z5741 u32 32)⟩,⟨(R Z959 u20 20),Z2435,(R Z4328 u32 32),Z6154⟩,⟨(R Z1357 u92 92),Z2731,(R Z5189 u127 127),(R Z6596 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6682 u59 59),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1493 93),Z2783,(R Z5323 u20 20)⟩,⟨⟨(R u72 Z289 72),(R Z7364 u52 52),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u109 (R u103 Z1911 103) 109),(R u64 Z3266 64),(R Z5645 u26 26)⟩,⟨Z671,(R (R Z2291 u76 76) u124 124),Z3719,Z5966⟩,⟨(R u93 Z1070 93),(R u113 Z2518 113),(R Z4500 u27 27),(R Z6267 u44 44)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6821 u88 88) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1535 93),(R u64 Z2848 64),(R Z5377 u20 20)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z7544 u59 59) u104 104),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u103 Z2019 103),Z3353,(R (R Z5692 u27 27) u127 127)⟩,⟨(R u80 (R u72 Z811 72) 80),(R u109 Z2324 109),Z3866,(R Z6022 u59 59)⟩,⟨(R Z1145 u88 88),(R u49 Z2591 49),Z4584,(R Z6422 u44 44)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6872 u52 52) u59 59),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u34 (R Z1734 u33 33) 34),(R u113 Z2928 113),(R Z5459 u32 32)⟩,⟨⟨Z504,(R (R Z7776 u44 44) u52 52),Z504,Z504⟩,(R u109 Z2115 109),Z3467,(R Z5718 u32 32)⟩,⟨(R (R Z907 u20 20) u26 26),(R u109 Z2365 109),(R (R Z4270 u20 20) u32 32),(R Z6090 u58 58)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z2673,(R Z5118 u26 26),(R (R Z6488 u59 59) u88 88)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z7183,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1815,(R (R Z3048 u124 124) u127 127),(R (R (R Z5587 u26 26) u27 27) u32 32)⟩,⟨⟨(R Z559 u76 76),(R (R Z7838 u52 52) u59 59),(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z2212 u44 44) u59 59),Z3633,(R (R Z5746 u32 32) u127 127)⟩,⟨Z969,(R (R Z2482 u104 104) u128 128),Z4364,(R Z6202 u104 104)⟩,⟨Z1405,Z2750,(R (R Z5246 u26 26) u127 127),(R Z6610 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6723 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1497 93),(R Z2810 u39 39),(R (R Z5343 u20 20) u26 26)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z7381 u44 44) u59 59),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u34 Z1936 34),(R u64 Z3272 64),(R (R Z5653 u27 27) u32 32)⟩,⟨Z696,(R u45 Z2312 45),Z3758,(R Z5982 u88 88)⟩,⟨Z1091,(R u49 (R u34 Z2528 34) 49),(R Z4520 u32 32),Z6278⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6851,(R Z87 u98 98),(R Z87 u98 98)⟩,(R u29 Z1569 29),(R u64 Z2855 64),(R Z5383 u20 20)⟩,⟨⟨(R u65 Z434 65),(R Z7625 u59 59),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u103 Z2025 103) u104 104),Z3375,(R Z5700 u27 27)⟩,⟨(R u80 (R u72 Z818 72) 80),(R u45 Z2330 45),Z3880,Z6038⟩,⟨Z1154,(R u113 Z2605 113),(R Z4620 u127 127),Z6430⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6979 u58 58) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1765,Z2982,Z5464⟩,⟨⟨(R Z508 u76 76),(R Z7789 u59 59),(R Z508 u76 76),(R Z508 u76 76)⟩,Z2133,Z3495,(R Z5723 u32 32)⟩,⟨Z924,(R u45 Z2394 45),(R Z4298 u20 20),Z6114⟩,⟨(R u93 Z1287 93),(R Z2678 u124 124),(R (R Z5137 u27 27) u127 127),(R Z6578 u52 52)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7257 u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1825,(R u45 (R u29 Z3121 29) 45),(R (R Z5599 u26 26) u32 32)⟩,⟨(R Z563 u76 76),Z2218,Z3642,Z5781⟩,⟨Z986,(R u49 (R Z2505 u33 33) 49),Z4386,(R Z6208 u44 44)⟩,⟨(R Z1409 u92 92),Z2764,(R Z5258 u32 32),(R (R Z6624 u59 59) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15536 ok15536)
