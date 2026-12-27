import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34357 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 918844280247222288) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130517865612050452) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 90170020102166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 4899086345) (lf 107213658325008) (lf 4899086345) (lf 4899086345)) (node (lf 16174686383) (lf 1134999473396383784) (lf 16174686383) (lf 16174686383)) (node (lf 16040845455) (lf 1130533262130511942) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 882802295128490022) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220741) (lf 963877534318641198) (lf 1220741) (lf 1220741)) (node (lf 100617327796375) (lf 8855355985369596788782) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1044931879700856840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 8560226107782356140102) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412526037914533249156) (lf 1080981571400237142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 9372026963314640552008) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 82472901722126) (lf 1925315) (lf 1925315)) (lf 3375377))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856010252) (lf 138546787385360) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769540) (lf 1130538756467507222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930637) (lf 129752439291926) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 10939531280) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 810742497369554988) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 16846094424) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789224625) (lf 936849889374634040) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675913) (lf 963877534721294388) (lf 1543675913) (lf 1543675913)) (node (lf 3825655849) (lf 9371765743541136310324) (lf 3825655849) (lf 3825655849)) (node (lf 14564376776) (lf 8560262102494514708488) (lf 14564376776) (lf 14564376776)) (node (lf 1693418338057388088) (lf 129757942218856) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 127005338427527) (lf 1135039060579942512) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 9372026971011221946454) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 936845489046421518) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 783718700582027304) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 138001864065092) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 1107982276363206692) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891447050372) (lf 900827139132686376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 9371864818334892130348) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449555) (lf 792710509358055432) (lf 16443449555) (lf 16443449555)) (node (lf 8389566579) (lf 1044953872617767000) (lf 8389566579) (lf 8389566579))) (node (node (lf 1212556) (lf 1080963973643788342) (lf 1212556) (lf 1212556)) (node (lf 1007679) (lf 7527172402059630149686) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 6789140486433576091660) (lf 8389402717) (lf 8389402717)) (lf 16980590836)) (node (node (lf 57727112224777) (lf 810742494416699408) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 1130522262853320712) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 6051207677487115059220) (lf 7449927751) (lf 7449927751)) (lf 3408175))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 7527172394363048755240) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 1130534360702631992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541540398) (lf 7969885242734605287460) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1225023080250851336) (lf 878300894926897196) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633258023) (lf 9297969756748374245422) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 6125057697579801018376) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 118759604551736) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894308389) (lf 1144024264971190339) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341879) (lf 1144014369366736950) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 8707800028486463782924) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443)) (node (node (lf 101716705222821) (lf 1135002771930857488) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 1130531059214909452) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1135017065582231568) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 1130537656821645332) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 828759098526203926) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111943) (lf 107214061027344) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686377) (lf 9372080988917983051816) (lf 16174686377) (lf 16174686377)) (node (lf 1071978771065159822) (lf 16845946950) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312605488510992464) (lf 11812519974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 188423) (lf 1080959579020197934) (lf 188423) (lf 188423)) (node (lf 135802505322663) (lf 8855401021365870575662) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 7969822176946659196936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913385) (lf 129755660517446) (lf 7986913385) (lf 7986913385))) (node (node (lf 25841275035655) (lf 1144031961552699459) (lf 25841275035655) (lf 25841275035655)) (node (lf 1663171) (lf 9298122895628379537484) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 7231862345302922264590) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1144052852273938448) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 138000521805862) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 6789149506826970382372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740152582155) (lf 138549404860432) (lf 24740152582155) (lf 24740152582155)) (node (lf 29140480991253) (lf 7527091331768779194412) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755344) (lf 1130538761970434152) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1085498367919390896) (lf 1107986675215024184) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972877321) (lf 1080971125033140276) (lf 5972877321) (lf 5972877321)) (node (lf 466997) (lf 9298077846437966217268) (lf 466997) (lf 466997)) (node (lf 1007709) (lf 129751499767816) (lf 1007709) (lf 1007709)) (node (lf 1007731) (lf 135255768875116) (lf 1007731) (lf 1007731))) (node (node (lf 8486285992611741450374) (lf 1144052852273938499) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1144052852273938528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 11812323342) (lf 16443613413) (lf 16443613413)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 6715425583125804515368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 138004279984232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 7969822192339821985828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3154255887) (lf 963877533915988008) (lf 3154255887) (lf 3154255887)) (node (lf 134702322458773) (lf 9371909854331165917228) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400341) (lf 6789041405042750504968) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 15570698344) (lf 16443662517) (lf 16443662517))) (node (node (lf 157236471513102) (lf 1144021519950659638) (lf 157236471513102) (lf 157236471513102)) (node (lf 1564843) (lf 9298059833138968330294) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 8560027917512914272268) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902529086)) (node (node (lf 10920940896786378440712) (lf 963864884028997648) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 1130537656016338952) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 6125057704176870785044) (lf 6912794663) (lf 6912794663)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 9298059825442386935848) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 1130512371275055172) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 108862657576996) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 107213927219244) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 819750796135940142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 90169080578056) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 130854232637496) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414891845003001860) (lf 112156629106723) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 7896125307828606435400) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 9002983962463372509196) (lf 876645) (lf 876645)) (lf 3449251)) (node (node (lf 128105521160357) (lf 963869282075574288) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 16845471756) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 129752305074196) (lf 7584161833) (lf 7584161833)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1080976068271767568) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 96767090581526) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1098975076168925206) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812293645844612) (lf 100060054863888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3557187603) (lf 7895990184446622285868) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395977) (lf 1130537660848177232) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 101166210285606) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838921751) (lf 1135002771931029550) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1135002771931267118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 7674728314962298044424) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 8707908152260916215888) (lf 7986815033) (lf 7986815033))) (node (node (lf 88859811084653856798556166) (lf 131954482479200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336097181701) (lf 1144026463994642508) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258181) (lf 9002749776382260445198) (lf 7047258181) (lf 7047258181)) (lf 3473689))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 7895981175048344272936) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 1130522264866586662) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 8560036937906308562980) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797105876965343236) (lf 139646432993296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 9297978762848117375020) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 15838699628) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986896979) (lf 13154779204) (lf 7986896979) (lf 7986896979))) (node (node (lf 5973155861) (lf 918834384642424867) (lf 5973155861) (lf 5973155861)) (node (lf 12416639145) (lf 9298122882434240004148) (lf 12416639145) (lf 12416639145)) (node (lf 1827027) (lf 6051171644292049518604) (lf 1827027) (lf 1827027)) (lf 2056435)) (node (node (lf 31338833174565) (lf 900812289282998288) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 1130484879457419272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 8707691943194918322190) (lf 16443547813) (lf 16443547813)) (lf 3408169))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 810740298346299432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 138005219508342) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 9002839860469435924516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95667109314694) (lf 1080971124227833896) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098977826827436180) (lf 9298239971626505338924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443285653) (lf 7674512142180183867400) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 16510222454) (lf 16443547829) (lf 16443547829))) (node (node (lf 417827) (lf 963880277192015939) (lf 417827) (lf 417827)) (node (lf 2056363) (lf 9298077847537477845046) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 90169349013516) (lf 1040479) (lf 1040479)) (lf 140204310388959)) (node (node (lf 92919941079177) (lf 1144008871808172048) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7969732111551181389844) (lf 15638257831) (lf 15638257831)) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 8855355982071061905448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 1130533261996294212) (lf 16040845521) (lf 16040845521)) (node (lf 16175194287) (lf 8781623046772594769956) (lf 16175194287) (lf 16175194287))) (node (node (lf 945853788350218387) (lf 810743601377476654) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957927) (lf 7527172397661583638574) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 8560036922513145774088) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 108864805060676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692598437) (lf 1080976068271767587) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9371864833728054919240) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 129751768203276) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 128104984289417) (lf 1144013269854748688) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 1130533258372415502) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404841) (lf 792723704437309462) (lf 132506789404841) (lf 132506789404841)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059428) (lf 1080981565829988368) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668971721) (lf 1130512368188047382) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930667) (lf 101165136543766) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 112163272884240) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 9371729710346070769708) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 1130533263338471512) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 8707908129171172032550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117657878806662) (lf 1144021519413788718) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 7969930263337716285448) (lf 6510288969) (lf 6510288969)) (node (lf 7852466233) (lf 134154378182736) (lf 7852466233) (lf 7852466233))) (node (node (lf 96218610196615) (lf 139646433230883) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 1080981565830070358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 6789149494732342476814) (lf 7315693605) (lf 7315693605)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 6715398561528040243240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 1130537658029604902) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 891809494249029668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 878297596123529256) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 9371846803936382615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728659) (lf 1130538762775740532) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 972891880533196880) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056277933637652) (lf 100062001127478) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 499763) (lf 1144013269855109172) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403)) (lf 14020088513050675347516)) (node (node (lf 57728185999399) (lf 1080956277062172688) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 1130504670667014152) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 118756785979406) (lf 7986815079) (lf 7986815079)) (lf 3391789))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 7896026211044618059816) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1130517868027969592) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7969876235535350530084) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 1144006672785104936) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 7527082325669036064814) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154513055892) (lf 6789077433839769534472) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896983) (lf 7969930289725995352120) (lf 7986896983) (lf 7986896983))) (node (node (lf 1466531) (lf 109964249792584) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 9298122883533751631926) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800657) (lf 11812306956) (lf 53332555800657) (lf 53332555800657)) (lf 1148555359906676926)) (node (node (lf 128104984289447) (lf 918829986595848208) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745223) (lf 1130504670935449612) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 936845489449074708) (lf 16577781959) (lf 16577781959)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879702701) (lf 8855401018067335692328) (lf 11879702701) (lf 11879702701)) (node (lf 13624729743) (lf 1130517868967493702) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 9076843009546522525732) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 900827139535339566) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 9298059828740921819182) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 882802293115224072) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 118760409858116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 1144026463994478659) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515697) (lf 1080973869248675912) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 81373390077966) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 8560081976655523119240) (lf 100062001020944) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 138000521658388) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 7969732112650693017622) (lf 128108474212521) (lf 128108474212521)) (lf 3342663))))) (node (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 963880277192015888) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013063) (lf 1130522263658627092) (lf 119311039013063) (lf 119311039013063)) (node (lf 1049465172316979368) (lf 792724803948953622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 40134926016521) (lf 94568939094032) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686313) (lf 1144006672785342504) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065159878) (lf 1130534361642156102) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856946257) (lf 972874287676063782) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1482901) (lf 95663954616366) (lf 1482901) (lf 1482901)) (node (lf 135801968418983) (lf 9298077843139431333934) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 11812274184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 8707800060372300988486) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113556504708) (lf 1135024764781297750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 9372081006510169096264) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 6125057700878335901710) (lf 1925283) (lf 1925283)) (lf 3408145))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 139646433230864) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 16845553686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930605) (lf 130851950936086) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 6442999824) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 8855247897879028072492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 1130533264412213352) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 972878686393663544) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825393685) (lf 98966986031156) (lf 3825393685) (lf 3825393685)) (node (lf 466999) (lf 900818887963639860) (lf 466999) (lf 466999)) (node (lf 778333) (lf 118756383326216) (lf 778333) (lf 778333)) (node (lf 1693417238545760312) (lf 134155988795496) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 127005875298439) (lf 1144046255204073539) (lf 127005875298439) (lf 127005875298439)) (node (lf 15369576645) (lf 9372081014206750490710) (lf 15369576645) (lf 15369576645)) (node (lf 16443580645) (lf 972874286065451022) (lf 16443580645) (lf 16443580645)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 8855220874082240544808) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 138001998282822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 11812503588) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 918826688060915747) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 963864884700430380) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 6789032397843495747592) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 1108004267401068632) (lf 8389566517) (lf 8389566517))) (node (node (lf 157234323701774) (lf 1080971125167358006) (lf 157234323701774) (lf 157234323701774)) (node (lf 417835) (lf 7896107283534492270646) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 7231862344203410636812) (lf 8389369933) (lf 8389369933)) (lf 16980590828)) (node (node (lf 57728185999369) (lf 819749693805658128) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 1130531058946473992) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 792716007721582612) (lf 7449927719) (lf 7449927719)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 7896107275837910876200) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062963875027648652) (lf 1130537659237564472) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194347) (lf 8560181053094384680996) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080250834952) (lf 900827139401121836) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633159703) (lf 9371756733043346669614) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 792723703497785352) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 8707908139066776682552) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078338053) (lf 1144024269602144328) (lf 29140078338053) (lf 29140078338053)) (node (lf 516143) (lf 9298239977124063477814) (lf 516143) (lf 516143)) (node (lf 1585320401457315920) (lf 114358605185036) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326211)) (node (node (lf 97318121808009) (lf 1144009971319816208) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 1130533258238197772) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161893) (lf 7305793440084505690132) (lf 7584161893) (lf 7584161893)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1144024264971190288) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 1130538756333289492) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 936845489583292438) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 98966985670672) (lf 110512261111941) (lf 110512261111941)) (node (lf 1080961229026328744) (lf 6641611587432091074604) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1071978771065127054) (lf 1130522267685158992) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657386792662171728) (lf 7674674288259443916838) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 450583) (lf 1080971124630487086) (lf 450583) (lf 450583)) (node (lf 135801968320663) (lf 9298122879135705120814) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 8560117987306438590472) (lf 1777753) (lf 1777753)) (node (lf 7986913369) (lf 8560262142076933308496) (lf 7986913369) (lf 7986913369))) (node (node (lf 56628003282983) (lf 1144031966183538774) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728707) (lf 9371909871923351961676) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 7305649321597894688782) (lf 1876069) (lf 1876069)) (lf 3522833))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 6420241649148895789096) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1130504672680280102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016824881924623630630988) (lf 7231871364596804927524) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42332338626571) (lf 138546787147792) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412517) (lf 7896026213243641315372) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 16846225512) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367650955440) (lf 12349472824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155863) (lf 1144013272338382900) (lf 5973155863) (lf 5973155863)) (node (lf 466985) (lf 9371864822732938641460) (lf 466985) (lf 466985)) (node (lf 778315) (lf 134149546344456) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 135256305746036) (lf 1007723) (lf 1007723))) (node (node (lf 8486322021408760414342) (lf 1144052856904466556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 7231952417295469838350) (lf 15906676933) (lf 15906676933)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 7379508369780556333096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 138004548419692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 8560118002699601379364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448974183116652550) (lf 92369916264488) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 828761849185206420) (lf 1080958476085887020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443449541) (lf 8559928836122088685576) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 15839133804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1288081174635397134) (lf 918844280247222339) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 2056383) (lf 9371846809433940754486) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 8781388846397831544844) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 10920940896786378424328) (lf 94564442800144) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453701) (lf 1130538755527983112) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 6789140490831622602772) (lf 16040927463) (lf 16040927463)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 9371846801737359360040) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1130517868833275972) (lf 14966988999) (lf 14966988999)) (node (lf 132507192058031) (lf 114360215797796) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1080971124496269356) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 8855256906177794457646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415315) (lf 792724803009429512) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975260727) (lf 134152767569976) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414894044026257412) (lf 112161125564492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 918844281589432392) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 118756651761676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 128104447385737) (lf 98962489376784) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 1130494775464869902) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047028777) (lf 130851816718356) (lf 7047028777) (lf 7047028777)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1135019264605519888) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 138000521674774) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1107982275423682582) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 107214597963792) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717953587) (lf 783720899605282860) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418185) (lf 1130538760359821392) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 8560226090190170095654) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782145171) (lf 1135014320159031342) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1144009971320225838) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 107761266884616) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 9003056057440805912656) (lf 7986683961) (lf 7986683961))) (node (node (lf 88859811120682653817520134) (lf 138549404860512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512800755778) (lf 9298239989218691383372) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258149) (lf 9076536752677232869390) (lf 7047258149) (lf 7047258149)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 774711501327269928) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 1130531060959739942) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 91270471270436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 139651063988240) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 9371765739143089799212) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 16846258284) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577896691) (lf 972886382975057990) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155849) (lf 963870381587218467) (lf 5973155849) (lf 5973155849)) (node (lf 12416622761) (lf 9371909858729212428340) (lf 12416622761) (lf 12416622761)) (node (lf 1827019) (lf 792711609138135052) (lf 1827019) (lf 1827019)) (lf 2056427)) (node (node (lf 22542605918217) (lf 918826688060915728) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 9076626824669780443150) (lf 15369543845) (lf 15369543845)) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 97318524510375) (lf 9371756729744811786280) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 2056368) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 9076626836764408348708) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9346855575561) (lf 1134999476013858856) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476296204436) (lf 9372026947921477763116) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134154915823812) (lf 81372987424776) (lf 134154915823812) (lf 134154915823812)) (node (lf 1135041812513980596) (lf 8707746009480191049784) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351843) (lf 963880284506996808) (lf 1351843) (lf 1351843)) (node (lf 137451705614506) (lf 9371864823832450269238) (lf 137451705614506) (lf 137451705614506)) (node (lf 1827031) (lf 828759097855115276) (lf 1827031) (lf 1827031)) (lf 1148555360443678942)) (node (node (lf 128104447402149) (lf 810743593928343568) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852103) (lf 1130493675819008012) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 8560027921910960783380) (lf 16577847527) (lf 16577847527)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 9298077839840896450600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 1130537660042870852) (lf 14966988943) (lf 14966988943)) (node (lf 17114718443) (lf 9076770951952484466724) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 878300895061114926) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7896107279136445759534) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8707610875103090622472) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 8560226106682844512324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229469349) (lf 1080976073842098252) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 963880277863219272) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 6051198666989325418510) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 128105521160329) (lf 900819985864507408) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135164195684672269221896) (lf 16845488142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 6789140491931134230550) (lf 128108608430249) (lf 128108608430249)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1135024762163740688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013001) (lf 1130517865746268182) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792478765) (lf 107762206408726) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 117653516083216) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 6715425585324827770924) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 1130534362850115672) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 127554489745446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117659959222418) (lf 819754099167117364) (lf 117659959222418) (lf 117659959222418)) (node (lf 3825655861) (lf 7527091336166825705524) (lf 3825655861) (lf 3825655861)) (node (lf 794713) (lf 8560226073697495678984) (lf 794713) (lf 794713)) (node (lf 7047159865) (lf 135253889826896) (lf 7047159865) (lf 7047159865))) (node (node (lf 127005338443943) (lf 139648916504672) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512599404548) (lf 1135024762163822678) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 91268994875406) (lf 7852564549) (lf 7852564549)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 7379481348182792060968) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162629) (lf 1130538757541249062) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 972874287541846052) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 819747502097350696) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 918828888426643500) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 16846323828) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 1062963873080770640) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933637640) (lf 107214598307894) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 499755) (lf 9298239976024551850036) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 792716007184711692) (lf 2056395) (lf 2056395)) (lf 14020088513050675216444)) (node (node (lf 57727112241161) (lf 1134999473395925008) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1130511267736879112) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 127552879132686) (lf 7047274567) (lf 7047274567)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 819747497601056808) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697860) (lf 1130522266074546232) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574767) (lf 8560172045895129923620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1224988445433233416) (lf 1144021519011135528) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 7896017207143898185774) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154915709076) (lf 7305586267904576503816) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986896951) (lf 8560226100085774745656) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9371909859828724056118) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 8707691942095406694412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 101716168335497) (lf 963865983540641808) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 1130512367516958732) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 972874286468104212) (lf 16577781927) (lf 16577781927)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 9298122875837170237480) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040681615) (lf 972886379418288198) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 127554355527716) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220755) (lf 918829986595848227) (lf 1220755) (lf 1220755)) (node (lf 101717107859607) (lf 9371846805035894243374) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 891809492369981448) (lf 135804653068439) (lf 135804653068439)) (node (lf 135805189939383) (lf 8707908145663846449220) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6641602578041397330052) (lf 1144026468625399884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12752191664) (lf 1135017065582428232) (lf 12752191664) (lf 12752191664)) (node (lf 1892547) (lf 6051207674188580175886) (lf 1892547) (lf 1892547)) (lf 3162383)) (node (node (lf 8560118005452542083208) (lf 1080963973643681808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 1130504671472320532) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 8560027923010472411158) (lf 132506789159081) (lf 132506789159081)) (lf 3375433))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 109957605818384) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 1130531059751780372) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 7305658333195195957270) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 4899282953) (lf 107213926793232) (lf 4899282953) (lf 4899282953)) (node (lf 132503030833321) (lf 9298239969427482083368) (lf 132503030833321) (lf 132503030833321)) (node (lf 999913480043151502) (lf 1130537660177088582) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856913489) (lf 1044931881714122790) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 107214061436974) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 9371864819434403758126) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 7231952413996934955016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 114362497499206) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368103) (lf 1135024762163740739) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 963882476886474828) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 792723703900438542) (lf 1990851) (lf 1990851)) (lf 3440913))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1135039055815114768) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 138000521789476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 135249997512726) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 909820592747806859) (lf 13087014928) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 12396644407632368042000) (lf 1130534363923857512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1085498367919587504) (lf 1044936280431722552) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972877333) (lf 98962489499700) (lf 5972877333) (lf 5972877333)) (node (lf 3825639465) (lf 918833286473154612) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 8707908112678497615880) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 135255500439656) (lf 1024123) (lf 1024123))) (node (node (lf 6715398561535624495238) (lf 1144046259834699888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 1135039055815114848) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 1044931880103510030) (lf 15638241477) (lf 15638241477)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 9297942731852075089960) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 138002669371472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 7231952429390097743908) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973579) (lf 918826693899681832) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025317) (lf 8855401020266358947884) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400389) (lf 6051171642093026263048) (lf 16443400389) (lf 16443400389)) (node (lf 16980549875) (lf 14496956504) (lf 16980549875) (lf 16980549875))) (node (node (lf 157236471185422) (lf 1135007169977540662) (lf 157236471185422) (lf 157236471185422)) (node (lf 11585104751533025017898) (lf 900819987475267638) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (lf 139105000128748)) (node (node (lf 10920724715757726105608) (lf 900814488306286608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503777927) (lf 1130533257969762312) (lf 15503777927) (lf 15503777927)) (node (lf 7986798663) (lf 7674521155976508391444) (lf 7986798663) (lf 7986798663)) (lf 3506479))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 900812290893873192) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415751) (lf 1130538758749208632) (lf 14027415751) (lf 14027415751)) (node (lf 132507192090799) (lf 8781541981979301953572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 918841537910636588) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7527091332868290822190) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 6789140484234552836104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798647) (lf 127555697705016) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894341157) (lf 963882476215304259) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 9372026953419035902006) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 8560262104693537964044) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 128104984289445) (lf 819754091852234768) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745221) (lf 1130537656284774412) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 114359142055956) (lf 7047258185) (lf 7047258185)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 963882476215304208) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 16845537300) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 972874286602321942) (lf 15906726091) (lf 15906726091))) (node (node (lf 92368171745412) (lf 107214463729680) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 6715398563727063498796) (lf 1466419) (lf 1466419)) (node (lf 1071978770662473870) (lf 1130531063778312272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792527921232) (lf 8560118003799113007142) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 712727) (lf 1135002771930857507) (lf 712727) (lf 712727)) (node (lf 7010591510958326464662) (lf 9371909855430677545006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8707691939896383438856) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913337) (lf 9002983999846767853648) (lf 7986913337) (lf 7986913337))) (node (node (lf 30239724199943) (lf 131952334995552) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 1080976068271931468) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 7969732108252646506510) (lf 7315726437) (lf 7315726437)) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 6715389554328785485864) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1130511269750145062) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 7305658340891777351716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740152582149) (lf 138551552344080) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339638464533) (lf 819749696624312364) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 1130534364192292972) (lf 16174948557) (lf 16174948557)) (node (lf 1085497268139327664) (lf 891820490170613828) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825377289) (lf 1144021519816441908) (lf 3825377289) (lf 3825377289)) (node (lf 12416639157) (lf 963869282746941492) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 135249057988616) (lf 1007711) (lf 1007711)) (lf 2072827)) (node (node (lf 8486322024707295297670) (lf 783718697226534928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 1130480481410842632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 7305739393590442262542) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 7527082322370501181480) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323595) (lf 138004682637422) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 8707691955289546227748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222795) (lf 92365419733032) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319140) (lf 1135001672419639340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564237461) (lf 78074452492296) (lf 14564237461) (lf 14564237461)) (node (lf 139104664461493) (lf 15973351534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 918834385984782390) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 9002749775282748817420) (lf 8523604055) (lf 8523604055)) (lf 14093884496544365527102)) (node (node (lf 97318121824421) (lf 1080958476085461008) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 16845438984) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 7231862348601457147924) (lf 16577798375) (lf 16577798375)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 7896125290236420390952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130522266879852612) (lf 16040730823) (lf 16040730823)) (node (lf 17114734831) (lf 8560262117887677497380) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 1135014320024813612) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 9297978763947629002798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 6789149491433807593480) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 135252279214136) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 112156629106755) (lf 99517413531813) (lf 99517413531813)) (node (lf 2089151) (lf 8855355999663247949896) (lf 2089151) (lf 2089151)) (node (lf 1892581) (lf 9003056020057410568204) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 101716705222793) (lf 1080962874132037648) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933703852041) (lf 828740405016592398) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 134150351650836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1144026463994478608) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 1130504671606538262) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 11812388886) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109962438189190) (lf 109964249595920) (lf 109962438189190) (lf 109962438189190)) (node (lf 92487031301390908245950482) (lf 8855220876281263800364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 16846028880) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192074449) (lf 114360350015526) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145159) (lf 1144009971319816227) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 9298239972726016966702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729175) (lf 7674737322161552801800) (lf 729175) (lf 729175)) (node (lf 7852597337) (lf 127557308317776) (lf 7852597337) (lf 7852597337))) (node (node (lf 88859811120685952352403462) (lf 138546787385411) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953832472922519257092) (lf 9372026965513663807564) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 90169483231246) (lf 7852630117) (lf 7852630117)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 9371720700947792756776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130533259983028262) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 828759099465728036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472331) (lf 878296496611885096) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 7527172396562072010796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761491) (lf 1130538762373087342) (lf 1761491) (lf 1761491)) (node (lf 16443662515) (lf 1044943977013116998) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683465875464) (lf 963870386754863158) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717040857256) (lf 1080962874132398132) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056415) (lf 6789041407241773760524) (lf 2056415) (lf 2056415)) (lf 2072701)) (node (node (lf 57727112241189) (lf 963862685005709328) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 1130494775062216712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455)) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510351) (lf 7379517376979811090472) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1130511270958104632) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 101166076067876) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898509) (lf 1135014319756378152) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 9372080991117006307372) (lf 1499191) (lf 1499191)) (node (lf 118761350267028) (lf 6124994647185017716744) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023543) (lf 107764488110136) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 109962102308936) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 963870382258569270) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 936845488912203788) (lf 17114587351) (lf 17114587351)) (lf 1148555360443678910)) (node (node (lf 101716705222823) (lf 819750793317302288) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874311) (lf 1130494775330652172) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 792724803814735892) (lf 16040911047) (lf 16040911047)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 9371864816135868874792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1130538759554515012) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 118758262374436) (lf 16040943791) (lf 16040943791))) (node (node (lf 3556941843) (lf 819750800632234030) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669491) (lf 900815589428756526) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 91268592222216) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 8707800059272789360708) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125905424130181) (lf 1135019264605519939) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564857) (lf 8855401035659521736776) (lf 1564857) (lf 1564857)) (node (lf 1876131) (lf 792714907807285262) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 6789194545579406164104) (lf 918834384642424848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527523827993837576) (lf 1130485979774369812) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 7231862349700968775702) (lf 132506789388489) (lf 132506789388489)) (lf 3227975)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 1144031961552699408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 1130531059885998102) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564993069) (lf 114359276273686) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11476770955) (lf 117660831105040) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 7527082324569524437036) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1130537661385048152) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 129753513033766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870385950048390) (lf 900827139937992756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 7896026217641687826484) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 8707800026287440527368) (lf 729161) (lf 729161)) (node (lf 1693418338862825528) (lf 127557845188696) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100617059360903) (lf 139646433230915) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963909) (lf 1144031961552781398) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 828759097989333006) (lf 7852564517) (lf 7852564517)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 7527055300772736909352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 16845684774) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 1044931881579905060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835717) (lf 900812289282998307) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 8855355984270085161004) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 16846340214) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1107999869354557520) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933621256) (lf 1080963973643681827) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 516147) (lf 9372026952319524274228) (lf 516147) (lf 516147)) (node (lf 137453853360330) (lf 6125057699778824273932) (lf 137453853360330) (lf 137453853360330)) (lf 14020088513050138345532)) (node (node (lf 31338833158153) (lf 1144006672784883728) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 1130512367248523272) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 129751902421006) (lf 7047274535) (lf 7047274535)) (lf 3506477))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 8855256902879259574312) (lf 131404458762415) (lf 131404458762415)) (node (lf 936861435992506508) (lf 1130531062167699512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324271) (lf 9002893903664964468772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035389073414974177288) (lf 783720904101576748) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 810743596881182766) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 7674521149379438624776) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 9002947957855609290808) (lf 8523800679) (lf 8523800679))) (node (node (lf 29140078370853) (lf 1135017065582231619) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 1080963973644025910) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 101164465455116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371)) (node (node (lf 128105521160359) (lf 95663954444304) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1130517865075179532) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 11812372500) (lf 15503777959) (lf 15503777959)) (lf 3473723))) (node (node (node (lf 1140924421) (lf 3539327) (lf 1140924421) (lf 1140924421)) (node (lf 11879702697) (lf 9371909852132142661672) (lf 11879702697) (lf 11879702697)) (node (lf 14966907023) (lf 1130522267014070342) (lf 14966907023) (lf 14966907023)) (node (lf 9372026984762366017710) (lf 129753378816036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147925139) (lf 918841538044854318) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 7896125293534955274286) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 936845488643768328) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 129755526299716) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 8412526040113757855906) (lf 117654187327555) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 1144024264971386952) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 792716007318929422) (lf 1892515) (lf 1892515)) (lf 3211535)) (node (node (lf 8560118009301034123400) (lf 1135007169977434128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125765) (lf 1130511268542185492) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 8707601875600417259542) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424585))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1080973869248479248) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 1130533258775068692) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992018976014504) (lf 91269531746326) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 79791760605864921497911300) (lf 95668450738192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074081079438) (lf 1130538759688732742) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722695761) (lf 1107982276497424422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 188435) (lf 1080959575597105187) (lf 188435) (lf 188435)) (node (lf 105015642742935) (lf 963865984212058158) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 7674674271766769500168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372058511608756486326) (lf 118760544075846) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 8855401037858544992332) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 6789140487533087719438) (lf 1990819) (lf 1990819)) (lf 3457297))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 1144046255204073488) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 16845668388) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792429613) (lf 792724804888477732) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 131954482479120) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 9371756731943835041836) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716465226405969936) (lf 1130537662458789992) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 1098979475960266808) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825393673) (lf 107214464090164) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 8855355988668131672116) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 127552476479496) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 134156257230956) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707362447522) (lf 1144052854756982908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369543813) (lf 1144046255204073568) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 1107982274886811662) (lf 15638241445) (lf 15638241445)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 9371729708147047514152) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 138003206242392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 7305739405685070168100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973575) (lf 918841537642201128) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025301) (lf 9298122878036193493036) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 792711608869699592) (lf 14161584277) (lf 14161584277)) (node (lf 139104664576181) (lf 1108013063494090856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 157236471513110) (lf 1144014371850010678) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564851) (lf 8855337975369133785142) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 7969732107153134878732) (lf 6510338135) (lf 6510338135)) (lf 2089087)) (node (node (lf 10920940896786378440740) (lf 918828887084204048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466154191170060422) (lf 1130534357481406472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 82473304375316) (lf 7986798631) (lf 7986798631)) (lf 3195187))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 8855337967672552390696) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730827) (lf 16845832248) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735783) (lf 9002902910864219226148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 94568939520044) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 7896026214343152943150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 8560027915313891016712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 129754720993336) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274378863047984037892) (lf 963882483530252364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1040447) (lf 9372080996614564446262) (lf 1040447) (lf 1040447)) (node (lf 843877) (lf 8707836057283482812428) (lf 843877) (lf 843877)) (lf 3416479)) (node (node (lf 101716168319113) (lf 918833285130780688) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 1130538755796418572) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 118757188632596) (lf 7584161865) (lf 7584161865)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 112156629106704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1130494776001740822) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1044931880640380950) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960357789828) (lf 100066497314832) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 7527055302971760164908) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130534362313244752) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 8707691956389057855526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 1135002774548742190) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1080959575597514798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 101164197019656) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 118761215164496) (lf 7986815065) (lf 7986815065))) (node (node (lf 56628540203047) (lf 131948912312387) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505183301) (lf 1135019264605683788) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852597349) (lf 8560027918612425900046) (lf 7852597349) (lf 7852597349)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 7379472340983537303592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 1130512369261789222) (lf 1679563) (lf 1679563)) (node (lf 139104396091627) (lf 7969741127546529169444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217707533) (lf 139648916504592) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 8855256905078282829868) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1130537662727225452) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 1044942877501489220) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972860937) (lf 900827140072210486) (lf 5972860937) (lf 5972860937)) (node (lf 101717107974313) (lf 8855401024664405458996) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696389844770111562) (lf 5460875833932270125068) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2089211)) (node (node (lf 1384489) (lf 810740295393411088) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 1130481580922486792) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8560117990604973473806) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 7896017203845363302440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 138005085290612) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 8781478931584518651940) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 107213658783784) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319124) (lf 1144008871808598060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443449493) (lf 792714907404632072) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 16376004724) (lf 16980549813) (lf 16980549813))) (node (node (lf 319523) (lf 963880282359513160) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 8855355989767643299894) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 9076536751577721241612) (lf 778327) (lf 778327)) (lf 115457101795695841518534718)) (node (node (lf 101716168335525) (lf 1135001672419213328) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 1130481581190922252) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7305649324896429572116) (lf 15638257863) (lf 15638257863)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 918826689403387944) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1130531062973005892) (lf 14027382927) (lf 14027382927)) (node (lf 140203907735727) (lf 8707836070477622345764) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9371765740242601426990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 7674737355146901635140) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95119098552453) (lf 112163273048140) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 9298077857433082495048) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9003074034455920082956) (lf 1925349) (lf 1925349)) (lf 3383707)) (node (node (lf 128105521225897) (lf 1135006070465789968) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874249) (lf 1130531059349127182) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 6125057705276382412822) (lf 132506789404873) (lf 132506789404873)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 11068316684945203691532) (lf 117654187327504) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 1130511268676403222) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 7674674279463350894614) (lf 1941613) (lf 1941613))) (node (node (lf 109962438189188) (lf 112155286855696) (lf 109962438189188) (lf 109962438189188)) (node (lf 12282405043) (lf 9297942734051098345516) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1130531064315183192) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 118758396592166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100065692762246) (lf 1144009973803499566) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 9372026949020989390894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 108860778528776) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 129756331606096) (lf 7852597305) (lf 7852597305))) (node (node (lf 100617059377319) (lf 138551552344160) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 792724803412082702) (lf 7315693637) (lf 7315693637)) (lf 3440927))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 6641611585233067819048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663115) (lf 1130534359494672422) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 882802294994272292) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 783718705078321192) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 900814489917128748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1990867) (lf 16846274670) (lf 1990867) (lf 1990867)) (node (lf 16577880275) (lf 13288996934) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056275651919880) (lf 963877534855512118) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516157) (lf 1135006070466150452) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 6051198665889813790732) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 31338833174537) (lf 92365419511824) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 138000521560072) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 114358739402766) (lf 7449944167) (lf 7449944167)) (lf 3375405))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155303) (lf 7527091329569755938856) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 1130512370469748792) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 7305793448880598712356) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44531361898505) (lf 1144006675268616232) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796967) (lf 6715425586424339398702) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154915823764) (lf 792716006916276232) (lf 134154915823764) (lf 134154915823764)) (node (lf 8523800691) (lf 108863999754296) (lf 8523800691) (lf 8523800691))) (node (node (lf 1400995) (lf 109957605818435) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 8855401025763917086774) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 972874285931233292) (lf 2089183) (lf 2089183)) (lf 1148555360443547838)) (node (node (lf 97318121824393) (lf 900815587817930768) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 138000521592844) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 828759098391986196) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 963862685677174824) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040681671) (lf 16845930564) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 8707908128071660404772) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556941829) (lf 878301994572759086) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 8855337970971087274030) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 828759097586679816) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 114362363281476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413499013) (lf 1135019269370642508) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564849) (lf 9298122893429356281928) (lf 1564849) (lf 1564849)) (node (lf 1925351) (lf 6789068429939049660430) (lf 1925351) (lf 1925351)) (lf 3195149)) (node (node (lf 8560118009301034123428) (lf 963870381587218448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 1130494775867523092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 7305649325995941199894) (lf 132506789388457) (lf 132506789388457)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 131948912312336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 1130537656955863062) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722662989) (lf 118757322850326) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476787339) (lf 6442737680) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 7896017206044386557996) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 1130538760896692312) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057660081) (lf 882806693846089784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117659959222406) (lf 963869287243235380) (lf 117659959222406) (lf 117659959222406)) (node (lf 3825655849) (lf 819754094670823476) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 114358336749576) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862694456) (lf 129756868477016) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 127005875364007) (lf 139651063988320) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 9298239994716249522262) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 882802293517877262) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 7895990182247599030312) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162573) (lf 138001058758712) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 1098975077108449316) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758734477) (lf 900812295390167080) (lf 13758734477) (lf 13758734477)) (node (lf 99517816152213) (lf 9298077842039919706156) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352197) (lf 5239505895649074839560) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 13960085584) (lf 2007157) (lf 2007157))) (node (node (lf 1220749) (lf 1080963977066709046) (lf 1220749) (lf 1220749)) (node (lf 516139) (lf 9372080995515052818484) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 792723703766220812) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 57728185999397) (lf 783720896249823248) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 1130517864806744072) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 134149948997646) (lf 7986864231) (lf 7986864231)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221903) (lf 9371765736944066543656) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 1130533261190987832) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503521126143666995246) (lf 9076680879959936892964) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225023080250851340) (lf 878297596391964716) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 30239992635415) (lf 8855247898978539700270) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 82472499068936) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800663) (lf 114361557975096) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139809902597) (lf 1135017070347386952) (lf 29139809902597) (lf 29139809902597)) (node (lf 516151) (lf 1135007169977778230) (lf 516151) (lf 516151)) (node (lf 1585320401457348696) (lf 7674737324360576057356) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3187075)) (node (node (lf 128104447402121) (lf 1080959575597105168) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 1130522263121756172) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 7674674278363839266836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491))) (node (node (node (lf 2751602697) (lf 92369915805712) (lf 2751602697) (lf 2751602697)) (node (lf 132503030849705) (lf 1080956277062631464) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040648847) (lf 1130531063107223622) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 828759099599945766) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 963865983540641827) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 918829987938271278) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 972874285662797832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 7969930297422576746566) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412490009117514285188) (lf 1080981565829988419) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 6789077437138304417806) (lf 1990891) (lf 1990891)) (lf 3244303)) (node (node (lf 8560118009301034107016) (lf 1144014369366392848) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 1130512368053829652) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461608) (lf 8781388851895389683734) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p34357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1162840c4f305fe046a83fc2410cbd41f621784889fef053c7fb507b8c1218b283cc6b90dfd41de2d285fea04b173c1c38407204941d612c8f9ea0e70dfc171902f209e40f681e87f688b311641d4505b8b4a416a838c5530a7941be1be8398a0db17047f845078a0e1eba12ac255044e027c107506b80ae4122834c6b506a50c260ec869d0bfd0c0e181830906a5419e43088310ad53f2e7e58650a0cb05540d543ff8b9e0ffc831c5a50c0541863f98ff2a0bf053c02a8ff78b8e3fda82ec60b0ca1416e1ff85fca0b30bf40d5505785aa047282ac37d20a700bc1cc5051841a0d4a7f2cfe50fd1413e0a785c903253e962e88fa4a09b17147f1504b8fee40f40c8504986fe171426f83b2a08f096c7cf504583da0252821c4b50a1141061128352a07f3db43f9503d903e1eb20b3c1670fcd40ee2bf867ca07308cc22c80c0a06f3fc481acfd7107140ce1be859b0731141e3f187f91fe10ebe1bf83ae8a0b14142988506a0630b8c80f502f8b8a138c1d94775903e1dd2816c06701250c562ec806b078d0c4e1898347062940ae01e9002a053168c3014fc9829a3f2280fc14f203d409e020806b01251dfe429877ea04b13c41e35023801a002408b50218012046280fc5bd00be064a80ec1f32037107c04a50198e4e15241b3874b202f3cc40a350158aa60edc27f4f6b80ee3daa7bac3731ee9047e01e808d0026030208dc11f002a046a809c153008e05ea32bc42f0909194e32b856f0ca540463928543015e149c314821d201f21ac3ddc84f0f750286245848301420342806c203049d402e2d98182898f131c29e50098d661b4a76ec6b30b5e1b4a17cc2f905ea0d4a6b0c0af1ac135b61b7830c9ad33b746b68d691e153cee07481189e2715b4786c56f0cf935b676e8eda9ad31c647894d65849e1c9c79d47f18fe235a438b8d648fe31c6c38c8d6c82cf217c3f88ff080670534019821502cd3b7676e8f0d0e2e3b6276ec71b0e2a3b72803c103059d401604d80d0a007026c06047059e9a0d4c35c82a28e031c042bc8704a00305540d6c5db0359112e1b5844a9fff21f43f0c3450fca1f827fec8770fa7216c3e94ffb8dfe1bf418585009f570bfc2804ec19f563b027fcc157040e00927f1c0571fc53fde16d81929feb005c2c44ff38b923fc61bf83b09fdf0dfc03183b29fdb0a5c1a94feb82aa175c2c447718f4e1dc27f4c1db0bae01a40d44fe780ca3f1a7f2c8610ee53f8e1bf83b1010e1fc442f87709fc31c246284fdf840a09aa7eec67b01a21212432c5890e621adc29e48598b9617fa3b3c8650ece208c2af47698ed221627edc5410e6d0e5e1be8396875b0dfc1d64fd98f3e3f5e42f87f09fab0b6c52a4fd3829a059a39cc7250e713f46033808e8e6f1c9439b4fcf8e4a0d5c39c4fcd86fa16441f083969f97089c1a94fc9855a164c01b81689f8f081404f80d09f8b1b3c3a04fc38932037a7e0c39d08b93efe39785550df21d5a7dec35f0216051a7ddc6cb0d8a1622293c3590c521cf2225c20504f209c2223c4470a4e112a79bc5430c423cda7dcc72f06da1d627dbc54f021a05147dac4e710261e5a3a1c72d0e821d0c35985a90b11001614086a48003001400080b1887a02c204bc153008216c416281e70301025604b800901293ece03380949f6313e429e4faf8ac21d347d6c87110413b1e412878f90b61e3a760cec11d4a1c4c7634fab9f563a8c3888ec29f571c6c3878ea89f530dcc3ad4fa78b4e074c3004fa582aa0bec0ee81aa9f47164c0b347a5870e1e927d0c3710ea91316262853c9f3f05542e881d903513e761858f669f37027c13080d09f330a7c1a94f97852e0c3a7cac0d100360462421c0e902391d6e397875a89ef217c421446b88ca11ac27b853c9f2716cc02683a88fdb207c3f64f91822e006c06847a190c21e827b3c6b30e051e962788403078d1d96075835284af1d943d2425384ae094c1a947939ece1e4a7c6c46f1f193dfe7bf87929f1f1964138476f8f261dbc41085609f1b11b41384f8b8e5e06b42eb85db0eb53e262ed81aa9eef19ec7bb4f8782aa06b27c2c6c30da63a9a7c1c0ed022d3e0607481169eef10bc7bb4f7f90e620827bec10101f600927bdc57f0da53de67b485609eef12ac2444f758e5e155c33d87589ee705542ee81ac9ee312ac22e477990a61de2420c85310813dbe39687429edb21843f44f6b8bba06aa407c873101d1ee643387b89ed33cd44114f6790e6218a409c76910253d9613e837a9ec71fb440f87a28eab1cbc3aa4f618fd2218441d4f5f8d860d5c39d4f5d8c16193a7adc7cd10b621a27acc7690fa60ba27abc20504d93d562e685fc8c93081432481710471181e2d186d30af217f2302c6050ada181a7a9c23706a6056c14682b6909b174c37f476b8ed621327a8c87110c53d3e18b834d04e93d360ab815906a53d2e102823a9e93030c3c4c76b0f0e037a3b6c76d0f113d1e0b682368f97219c3e54f4587120e2c29e484b90961a327a1c62304393d0610283529e7f1dbc40784e69e7b093c1a182e8905f1e7c3d3c85f0f4d1d7e3af882f0ad53cee3a688790f87213c3e147bf90e61efa79cc0e900493cde345873d1097212c79ac86710c93cce43987929e6321ec3cdc82b0f3521c643988709e5f0cfc10e45658862116a2b1c5650a46158a796c4350905) (ReplayFast.packedGroup 6 0x37c60348f911be2024c021803d21e537c60eb8df093e70da41bd4315862a3e2c86989f3012a06bc0f98dff1be238cc8818e349bff43c471c49f3a20e0c564f983151b0937ce08783b2862b27cc6c790d31f1602546bd8d83062a362c0d781ed2206361a18ac3151b261c448228d8693e7025472189f31f16434c6f98f8b21660434064827d15e537ce0f681af1bee37bc6f98323212d27ce04a806b078e16d485b8f8b21a639ac0d78dff221a01ac85b83c70b6a06bc6ff8315062642144f980d51a92353c3888d4093e7280c08789f2a21b07b4035808f007a43b4859c10d140537fe6fd8def1bfe016c123868503221eac3d38847107242cc32f510b83be0252884c1f11c8543fe2de85c91cc53e2e2908f8a9f2b17343014f8b9cd63e2c7ca90ff220f07c404a4f8b9f16010c035808ea20b00e4819510385b2425a880ce531c9143fe71d83d31c7143f60348090a1f7173484d4ffb9ff638d2875d0eb20e543e681f83b2a1ef10bc22e4167806a41cc2dd8166a1eb075c0348fcaa1e734e46fd8df71bea438e2dd805d006a059c8394fa3901a1faa7c5cfa300d63e2c8718e5907c239b273cc5ab2185394e73c8e530e1e392a878c06b1f1543be21980a49e9f0dbc7a7477d8efa1dfc7b687f50acf159c1cb50ed81aa34fa875c0070fcd43a60eb8d84a1a7019c8698fd0a1cf3d8486250e59c8a10f46a050e387d60f7c72d50e1a18a164401c883b21bf3db483750dd9e66051a862c5910bd942de2ea83c6a12f3fcc81ed03d209d41ce21e8fcca09700c421e8394a02340447f94e798e261c6c73c502f8a6214dc2424f959f2a39841ea8e6ca0231fe43d781909ff738f40dc8e269f97096c7e2c5d703513e8e7d18e61079639627d1c3df07a6395a7cac3eb07a6398a7c8c5dd078d3e2e2e783c69ebf16a47e54f438bb63fea79bc7251e6d21ce2e990b690cf1704825486186b2404242fc06d1f21216e0368f9490a705547c5484f86b23d0a41bc38521b920d603290c486131684184483380c641ca415c37f205d20a60319096903f05347d145278e4a149a40ec72d1f891cfe392873e82d705340b54169829a05a21c9c37d07250e561be839487370df41cd4195829e06521d9c37f076506460a781908e931c9c3a4474f8e4e1d3a3a5c7270e95192613b864890371c947af473b8e4a1cea1dac37f07691cf6392873c8e9b1c9c3a647e587ca0e623cec7e50f391e2e3f2878a900f20ac41447e39056201a3b1c7e30ec51d8640f87608fef207c3fb4805909e20123ffc84f0ffd1ed642787b48f0f213c3c347fd90b61ff23e6c85b0f991ece42d87b28fb7219c3ed475d90ce1d72401c86710051f7643987dc8f9f21cc3e7480d90a6203214ac86105291dde4308776800f217c003456b906e15aa40cc8350ad51f7e419856a8a5f207429747dd903214ba3edc81b0a5d0d163ef83448fb31f6c1a247c78fba0d123aec7d906890a563e38294800f1d7400347618ec2001a3b1c763000d41b602e906ca0d7019c843504f80c6413a18ac3870629402e1ed906a8b33054c80540338b3200ca7f9c0631fe53f260df8fc88f4b01d43d24fa78ba23e9a7cdc06f1f351af639886bc841f055c10747538e5e1d4a3abc72f0ead1d663978758835305540d441a782aa069a0c1c153030506060a9818082fb054c0be417f82a605fa0d2c1550349185639986148e831cb43a043c7870e0f1a151c159054505ee0a9817a8e8b1cb43a243a9870a0ea27c4c0731f113ea62ab8fa8a15317648544fa580e63e9212ac15704a941d603790749f7f0dc47df4f7380ee3dca7c9c3851f25437622a83a8a1b70d341a4830ea1b300942bd81a8a1af434c04650d5896a13fa869c00d02311dee3bd87e68ad315a432f4fb383da3eca868c1db215d433e2ec82ff1ecd4336034815503ae09640d450cb8132032a1ccc0390731431e204838709de0c527f4c03f08b301a486342678b5611620d5c1db00d205547f485d704c6099c0d5505980d2076c82c47af8fc61eba841c1b9210506ae0d590c985e20d4a863c1d7011943160f6808ca18710bc22f50c18086105481650bf8c163cb285ec5d30c1616227c4c15506163e2281ad0350bd942ee29b8508a173055417e85db034d41660aa905887330df42c88398a16f40ec37e505386fa16448294193829e064a841c14f0b7a420a12ac60f04a90ec61bf82d50762413a825c14f20da091c82543b18f5e1f8c3fc83b0835b01cc0aa830b035942d62dd8ff0a16715a42f650af82aa42ba858c0cd00493dae0aa830b1ed542be17d8f6aa06f16ec81b50598bb64162856c60d0a7942ae11683529f5319ec7d4502580ea4092261c4c30a7911f623e853ca1530e1c03a84fd078d20c632f856b108a21844184faf8a923eba853c3690621122e217853c890f121c299848a8ef7217c3bd484790a6211a852c03f0125428e32f87af0fc62122850c043011d427e2ab8f448faf21cc3eb8344a13b15c42fe505b8b9e416a84dc6b30df942662d0860b0d1e19422b3c5671fe1425e16c904ea12b05547b55093807e023a824c099209142460f98094a11b00fc0465049a11a4122847cff1211b032c845c77f0fe942262d185cd0bfd418629b853309fd1fa63f4886100c64182843c03d0119421601e808ea0c7105c831508385b2064a22cc3850092)) (q (ReplayFast.packedGroup 6 0x12946a440e7800201a40eb908d1f96059c73580e7000201a40b38e6b1c5e394c20085dd1ed606a41208d4d094b1c6c38a8e4f1c8a372c25285b70d0a19843f24d4fa10e351a6a4d0871a91039e0f6839901ce39826a6cd7b1c95352e0348fcb210e352a69ec3530ef3184c3bbc09d041d1296729909b1ca10e661cc8e63083e39821ccc409081639b2073c0690792102471d81d71f96421c73880e71a8d0c5638d870f1c6a416472040e78d0a02c66ff843d1bdd00060008e428063172c2d0868f0bfd00066ca800102ce0f247358031083e102c20b8d3d02ce00c420f80011cea059c20b83c91cd6039c2e48ff30fe61fe47b687af0162035418a8399094a04fc6fe44a58b923fcc3f98f6d0ff21ebc06a8399094a3704095812506f2372a252c0d51fe61fcc7b68d908733016c033906b1b9e0034013811d20660b546a681950b46091c8258d4a862b350c8358df5027e360a058c0e71cd6059c1e48ff30fe61ddc81a80b11f1637f409f8167082e102c20f902f09a9039e0b3840b1cd100c600080311c6639ac0b383c91fe61fcc7b6877701ce0c5473684151cb640e46a48e571cee08cc08f8439027e374c01c8394862b39ac1bc83c91f163fcc3fc87af0fe63db402e8e012106392420a8e371c8a16441c984390876362c08f40e782ce0eac28584210086373c0738dfb02560de472540e786f238b2018ce331cd6059c000803101ce0c5473184091cd90c560f6838d07920c542048df707320de4723439980b6420c38b8df107310c566fc8e6100d6421c18a8d4681cf41ac6e4403180b6053c0b383c91cd600c4731806b0802421c0468e5b1a923634013803f013210f46fd80e71ba500c67358167006239a40358401210e023401f8d89094a1fac3bc90391aa10396035808c80631c3c02d814f00ce41ac6e78031001a047471682ff01ca353a717ce630e36391a716c71b1ca938ae21d8fcc9bdf3e8c2534dc99b9238b42048e2e9b9307b4033814f00b637242048e4d1cc5372602d814f1cda03946a341ed9b9210240f64dc99cc2100472c46618e8e1f9c27b86608063041473484011cb61c6c38787150062391269ece2d1c5e38ac02e8f8b1bde13841d787f30eee40e469e8125027e372281cc0d5016137f669c812b06f235026e0cdc100720e5421c843b023e08cc6fe4d919b2240e2825c69710b140e669c904b1b8140d60b38417083e39647c58df502560de47224f8b80ce435a737c2410515399e217845a9cbb0dc41a94e578876165c1c940b1813200d40584315820e0c52726c0e51a890c561be805b029e0c526e7c0670119373602f90829b23049469b44a58fca12926c6cd8d1a9103961be80991bfe00d407287e69b1b00d41be80991b19362e1198e4c81cf0df407380071b15363621e80e51b171f9c1ca40e5800e039408c4d899bea360e0928dcc9af704ac6fd44a59bfe34da000d109000107b620a8e568003000472140319bea397c8678e5c8003059c0d783c903da00040188e311c96440c73181ed1c9610240958e6c806300040f681af02ce0f242528d831b0e0b6484b80311b1512960008167094a38ca6b9cff10d0a40d2252c1ed1caa01641e490830f5a1fdc7f9812b1cea1024734400183da059c0d783c9000235ec6c18d8f1b0e00c42528d8a8063102438d8d8c800338040f681670112022c0d783c9000236246c884211ae638cc0d78e6b21fe00c47238e451fe6164484b87f31fae0b547b68839023a431400d80e90d0e372c72680390466373a018c05b035e00c408e82d503261eb41cc87f71fe61c5c6f8c4cf1ccd00c602d81af01d20e6401881929b9f0e5c21c80c087331ea43d68f6d0fee3fcc72b83991b9d374601c906e9b2336240008167035e0f246b981ed0112022c0d783c91cd636447238e290b763fcc84b8fd705aa20e408e801b2072364c7264d91882a364420a8089011606bc1e48e6b21fe1c6c7308ff3212e3f5c16a8839023a006c81c8e6f1b27163434385ec9b1307b40b38089035e10242008d891c52016c79d8e4b0b7a39247228dcb22021f942ec87e70e2a1e9c72881930d660b543814d899b1239b40988f3b1ba5364638d8e2e9b131c6c73a4d3189160302000c1ed02ce02240d783c91cd600046b98d911b1235446988e2d21c638aa698c14f094a34c41be8e569a63026402d90ff094a395c01a8d309b130f240d78d73082a1c6c6c44d919c8e12947144d899cc212947174d739cc638c4252d09700630b5408d400183da059c04483c91cd610242008d731e7600046c48e4b1a82439406a8dff0fd6146c40684a480030df47178dd11a8e39b40a7805b0062035404c8dff0fce1fac003877900013626098871b1ba535ce7228e5902623cec6e64d319bfe1f9c3d380070326039482b439b885e3f0218ac099006a43aa0b3ce6b21a63e2c18a80691f2237c46bd8d8b00c243a40498027008600f401f8d891a6235cc21e81671b1e174409190291b0e364482c859b1b260e6c81f882a82cf01840b34df1862a442c6f8477b81961dec1ca50739bee37d469c805d013210f43bec77d019537c66f880949c6f392c6a081671c8937c673590d31f160c546f8805900d23e440ed81d71c7238d40958e369c7f03f40784e379c7a38d471d85bb210a3fc469f87f31eda37fc71b84cb0e2e38fa6ffc03520e5) (ReplayFast.packedGroup 6 0x45ce25a851f09a945c6164914ca2df082c138516d8c7218bc2c446c78d8e1b342c4516b8a9239dc7d6855ea2d301fc0714e7786c239da8b3cf7f0ac545962b180df105b1e2c41651638282134423151618bde0ef4210515f817605028aec5370a66140a8adc14904433dfc2af421b84420cec10d515384fe454a8acc8711e660d9c89881490cb2455e061848ca177154c85d848ca03312d42a983b70a3e405428086d5020a406283ec4ad20f9455621784609de73bcc68d83d11e014176348905ca2a7065c13751518a862014880514f832e07d28a6c5b10305411e2a983c3091909ce2aa875684df09cc1a4826e8a4f14fc8238526a29718fc22d5149832e0c4a8a1c66f2285451e36a8756a1b7436c13651458b4e060a8a1c3730eb1444e36183590c461ce4434886b0f9a1eec88951418f7e092289fc5db034d44f62a0881a90c3080c430513b897a03c289cc06f034944de84a8486a26b42a47c8830ea267196c898c3670aa21d32897c5e91d9144b63e682b6a25715547dc40a5886e0292894c0a7042d449e2d6817ea07715e481d51258a861cf2891c2031ca13ffe39386e1051e3ffc3a551218332067419a4f898e3e3e243a54ffd9ffa1d3a7c7c0c31f1d447e3eb87b70431447688b824ea237155c7dc51198b5a05f288bc79b0f8944560c38248a227057410c911186860ada887c17d221b16c4885c5ad0e8939de2a48e76a213080c10e51018c52150c39f50ff8a86149a878c7b90f9643c2879c3c5090d43c610e8343057143b63b08818a1d718f43198588a11f1534847485d900e2172874c19d04e9439e32d874ca1cb1b5408283129e73154479c47e38fc6110a7adc28f1eb50b9e0c282e69eb70d5c7ad873a82970d7c2a781110dce052c871c2e921af1f4c3cb50d38b5e0ea2867c5d7034d42ce438874ca15f06cc742509b9e6a1cea847c6df0e95422e11b85ad0301420e2f4868ca0e712d4280507187821622836c18705cd415e0378024a09319047b7504790da201c2ad5039a01e08623e3c28f030e1f1c3e1824aa06b0d9c3a58f31029140ce2e986fc9eb73d6c15c4fe390ea3f1679a881a9f870b441a682389f47196457580c308953e761a482389f171c7c7c4c76910ed3dae260853c9ec31bb43a54f3986c239de370874a8fc71f8c4364e738b6205f2738c8690ed21c8a402c86b100a1122736c23704121932734c5a90da615fc3264d6f809605ea6b3c1050daa0c426adcd5b1ace1c646b74e65832e09aa731c3310c0938162d3817c99df05f40bd856d001206a266dc0af019205247e18cd58f0e1e62029c05319b6018c0308cd499b7014c677805f19b5014e029805500ae3812730c5a7008205fa72fc06d1e71396e07582a2819701bc0654e4d8936393272cc6950c01395e2d385fe9ca716cc2068836816301bc0584e518fae1edc10e4e4f808e05fa726c7e9072d077e20681de9bf3012c6fc4e478b3e06aa722c3531c831ad41514e3980e60bec8324e37809616c416481809c5f083c1a946138c26083a716c1cf215d13b60f082c5030113a627684e90a79059e12381669bfb11a4239853c9ae716dc6b94dfb8b4a103c41bc049106d11f623c847c9bf307a42d38df7858606026f8c2af1be137d62d185fc9be316740b44def855a292a6e9c3d11fe1372e2e0802901b23f8a6e4c6a10c09370621886149b23173c3004771852e0c422e1c5c300aa035c12380870ee206426c6c4190c09141e28381949b1717740d44d8984460d4a6c1c069210d35ee26e85209aa30e5c7b085ec9a9f106c8424d4d80720ab40b44d4b8b6206026a4c29706de0c426a3c5a702fd0ebe2cd8039075d351625a90709a8701040474d398b3e3f4c7b1906e9a6f16cc0c047499ffe1d225e9c1d70129211e20d80949013010c20880908feb16cc0bf477d845e05fa3bdc04102f5171619181928ad3154c27f445580d6102c04843af8fd241ba0f6c0410119077e22a84b2835700ec83741678b7a06ec0c840cb84d2175c7c340b184d23f1204cd0e71bfd00060008d9480b3176c7ce4001800201a40b383c91cd602c420581df0ba2105c0d48241210e016406a90ed011a35146a18d4b004e170483687f30fea3db4423839520de126c2b44059800202c40ef8069210e17440d4824102ce105c205841f079239ac6a4805d03da202402c80cb1a8e026421e80350ef9032e03481df0ba206a4120908700b2032c69c8bd3025606ac6a040cb80ba026401a80cb20e61dfc27087f5075d016602e877b00b2422c1d741ed9a92017473580010162077c03490870ba206a41208167082e107c1e48fa51f1207b46a38e730132171484741ed9a9a3cec0f68d41026234da0f6c05d03d9353602e8d432092397a6a4c0010162059c2058069090e411c71c480982ce02c420584868ef739642708df4816302c47214661845a183c3bb4399806a10f41cc45678abe1f6c4114399894e202c4048f6d1fae159a0f6c099006a10f43bd40b181620eac000806903ae3f2c24340e7852e0b2a058c16701ce1024285839903da00041e48e6b1c7201a40eb8fcb210e39946a2868501aa02c202ccdf51a86016486544a5841a162218ac5310a6e1222073c00101ce38ec18a8e3c81cf0de4000806903ae39ac07380d51a9e000403481d7211a3f2c0b38e6b1c5e10042ee81a90482))) (q (q (ReplayFast.packedGroup 6 0x4b2e03990baa59340bc28052c780fe020453252c599d206d469352c384920d0c17252c1807e0b2a95fcb1123aa2d7a95ec29901d20b2a947d28f16bd4aee2578094a5731be43ad52b78f761e6295ac275039a09c2959c65b22394ac69188a92a0fb196483e52af9ab2034c6d451ffa3fe0b2a956c0d31a1d4aae3128b8ea553029c0a052a78c2e0872952c0c901bd43ce33c8025216243ca951c5550e054a8624d8b84a53f083430a529d819236a294dc3b708454a666da91391d210b7e79980c905be14b40a45271a4e2290294bcf450e854a5636a8fa8a5271cbc3968ba8a52319b4894463f8c7e3dba947ca81030e2c4283ec0c320f94a360648af4a51703245205289876e121a943cf3915594a1680b91e89acf47a46b38146a50705649224f8fa2623e3c8d15281868e0b2a93fc73304120d4a16fcf330f7e0b7c3eb527d8cb2030c93dc55320f948c62a89230a4f3019404847bd8e4a1ee43ae828d0f7949de3118203043149d60648b0ea253155c3ac47bd8596056c89481408f131e243cc476d8eda1ef2939d215158549c690a8a76a4df0a343eb526d86c60522858c0cf216149ae14c8f40a4d30c84755526781fe457a932c31f030e498e6ce91391cfd485606483632429498680280092005497e08182caa4bb1afc39d525b873a45ca92cc0711f8103e607c80ff0049495e35f9006a4ab182c11c52538aae1d5a928c34d0949493e1a682cca2ef0e248bb524d821a2d52925c2cd059e012c0bf48e791ce23a42c45249931a26442c452478c462aea30ac4350c29491614c8024a4870d8c88e42df84920b7c0a15241a35e0b4291fc78f02751bc637b86f0886709b491d8270886310c4219820e894b3d342528352a47b011c6a3523b80de419291cc6bf0e7148de14d8352a46b0e141c38420a467150c4b5523181920522429c07310a548be04684248d6f1adc2c447538aae1d4a916c1871d1148ae03481a4a45303546ac5227817e2e32905c4ab241548961ce845aa447027c10752218a3e41ca90fc239243b0aec1a9521b8206050290cc20104951bc637885889ee3029c7b851fb8c5247ea90bc4db09a614dc09f8460a42b153c0a4521389563f02908c4ab2185483e05f823aa41b02fc86151d5819247528edc28502da476c165477d808e1df2905c39d1ccd4826088854f028d212e310849b10964492903c103240b02fc0a051258c424492901c10305a548060b98588a3ff0d3411e51fd8e66183c1a951fb815e08728fcc15b051a0b32331c6630cd216228fbc4af0d5547d62a98488a3e709ec0bc82050471479605791688ccb1994335858899b70d8c66d4e4d894239321ccc3cb07313ebe3938fae85db0f3c1764d7387aa35ca8d0c5bd234102661f08098a1cf0d948734e79885e39e22cec27b23c90ace2ce82b29ba7015c6e9463b8a9e18ea889c3272225460e2d291829a7301b408c416780aa059a14ac03b1a7105460a88294a3d315448f44f6186c23d82300c1d90c0105f62d8817ca2030d64880405989e60162415c061105543e62d690f881d70b0407547f5809a1fd2730c1eb1cc13e4603b8f908b3301342cc50bd86da3ee485e8756a3e30d9c79988710aa247a40a386d5020a140a8f7c53f092e1582888d111042d47b68d785ad030247ae0808140a3d30d9c3a54d6d832e35b27b0c54d1ec1479e75c81291c1539e673c845ca3cb066c3358f5697bf2f7c29e4f3d86be0c8c08581430f321e5c3e187d31e793ed67da8146a3c7052466a80e0a3c3153c0868146a3bf152c39385611f5e208432c8f330896030c0a451dd8abe3eb43a54e6586de39928edc34d02da08e282bc26d04e2026c82b51d9885e01c422f51d78936037a8eac10b028501c60388488a3a7192c7b751d18ede05228e7c4ad218501c68028071090519be1b9866f0ea9473616b8248a39701a40eb8090a39301040f191aaa1f3011c11a818285db16ec01785910a2a43e483742eb85da0cf417540eb81d639028e3c42f1a8947166c28d970366331a8e1c51d0a3614545b942b3856605a26b9c0631ae5437e01d90dea38312ac32b51bf91f219ec4b151bd80da03427b1c59f1ec546ee0328484a023018c8084f6380763d8a433c06310cd465e2e89196a37342140fa51b780de03427fac0191fe93d8e1cb8f631fa540462e490109a9b167c6a651b58b220e5a1fdc3fb08a53de67bc873c88a7114c7c951af808e46ba8d9c04b235546c602691aa8c031a742e88600a35f16b411a817ea0c7173483143098ba20c228d6c69d0b4219426c8c69d0b4236428cfc065233d46ae118912689db16c4276482f905e3f4a6c6c6a103de36328d4c03d0121469e0618484a34b13b40c082c309ad468e2a88148a34316340dd85ec9b1701dc6c5519f80d612128cec5511e723cc47de4dcb87ae372a300c5a10c01466e0648ae6a30f16ac0218411230d46662e885fea06b154481a4f7b9ef6193a8cbc1dd0bfd465602584d8a2e3012c8b851938afe19528c8c0570765463e3058feaa31b0e141c38426a31705dc11b51898b5610348c3c453075146162bb8654a307104c30151818b6213628bfc44107d20e5a8bec54122b7152c8ad517b8ba206a28bcc4ef0621428e8518190a2ef0e1c246463b821a05120bec2c502f918c6318863b0b1145d62d585a909a5184639986110a79) (ReplayFast.packedGroup 6 0x33c688b824899db16a42d186a299c333b467081bf19e14cbe2d7845aa65314e426a53219506296c94592f8a4c7172c990515790061e1c22480df085a455a7dac54f1f6942be1028277047138f602a81929c4f389c71e90af1a01389e93181bb0382389a985c78b10a21a32973c06b090d4b86032806904d54b760698cf6a58308d40a052af86660dec0b6833305064b9a949c6411f3b3e741bd52858e5a1d047b782c7057a42ac0a052699a063a240d98e42a4c7338c0da8cea8fdb0dac3f6417782ee4b5a013c81d004d48fe7038b12a457175c33e518ba33a2c4a80bd26915d13d1e2ab87590eae19cc37846cd8d9a191c3a24e078aa20d9c14b830f05a2069e36a81052509009e013836b034d374632c91309b3748fc3cb41a7804e0db40d34d818772121a0d3c02706ea069a66ccb13233a2ba20d3c0271ba20d241a38f47004e0da46cd81851ba2069c89c81a524561744039836919b22ba47038a5a99b33364945810b1b01336666c8e078192498a66cccd91481366e6e8802706920d1c7a3802706d20d6c6cd8ae916c2032491887990f0e296c03f92ce8c2b43ac30a85889b37009c1b48d9b004e0d1c18f807f021638649608d0e9b374a2c54190350216381c42f8d9b05b636d2703d30b1c0d3d1e0b68f469ba30ddc0134ccb86ce154480b9130804f009c6e88ccb06660cb413c82051eea05ac03f92dc9d031b7c5aa4dd58cf63ea42ed84329ba3009c13c8ccb06660cb46e880269a2b0f3c68a4dd1840a09ac06782051eae462c33d92db02d705ac5414ccb804e1fb613c837a8f470d9c97042d1852e0c32013cccb2652009c199832d245642e486781a500e60b443aa8a8316c201fc0858cd685a34b6c0b5d19d14b5052e040851d0275009e9948ccb25260ccc1968027029601fc0b58ae901920aee68180651b5105ae03f810b1a06019c70a414b8632290452d928b06ba042c8ea87950f2e1e6c79a87d310f63ce4541872f02960a3419c835302d6481c08182d114dd052e0a582e914ee09ce36a8272804f332c9948027066601fc68190872435009e199832d004e290452d928b06ba042c8ea879b10f63ce4541872f06a63f1c6c0832d023615543ab8fb90daa196479e416b8452486a013c211054a05641a68299057608dc05980b9004a241449d88cf00fe061c9578e27211a02540468dd50792009c0218e810b3e05ac3d187ed1ba14abe0c38cea845708ac1a94da1a55e340a699ccc71a6603646d04cd980fe0c7c0858cd899fb2edc61f81c3189133066638cc101aa33f2996c42f09194cae29d848ca4c7331c93181c31b494ca6665837aa64f019c08b532590962bfa980d30115fd4c8e6ce885f1c114c862e6875aa6233f1c802823a8e930a343ae42d785ae1d2297dc10b064635fa97cc6e120694b161db92bd8aa6120a938d2c519e9332e1bc8ccaa08308bc7b0c2c30281332e141828720823d8414b9271257a0c442ed81a900de01a497c4cc5998a33240df8ccaa5f30a5c97c85ff02f2168c16652f9852e4c4497d835324ea088c2f48d271dca06f473d52bd850641047b09271052e01cc7cf81a90af64be407f931106a6088c95e8ff8a627319c65581bf184d4c466338cab03862f3297bc5db00de06a2938c297030a0a1c5208a7f25160d8c9838a830e5e3efc93887990f864bda7b0c2832082362c14381a7219e44fc91581a52272174403993110eaa4c4c85d8f60a627032497d53118eaa4c1297dcccd1b76070c6da5041a6220a5c1419041061a4b0497d52ada55a357297dc07f25f541069888297050e0a0c5208a7f260e2a0c3979040a6230a0c989931115d2032403f832b263f36d498ecd0f2637019498a808ca63317fc42c85cd0ea94c5e2e686fea62b002c068531385064a2c52d810b0646386442f8db4a62301fc987c31f021638648f98d0ea6134c24574530d8cb2446a985c55106ce38640a382db0f3621ec8f44f6195d22c1c589854f06ce3d840889016a6132d745b0930786c64b8a982ca4114fe296c541835d25c54c0e1b2908ea603471c58342bf857e0d4a97fc42d08911d261ae82db04861d22960c0672582023297ece9119ea06f471952fb8656343a97cc459258305dc96040ff82ee03fc16552f58cb21d6294cc5d320761bfa949d29306ea4a4c94c820506660de4540807f25ba4a4c1968b5f06be4a641bc8f5725c219ec5d452e9807a08da96ecd0300d2462e8c5808ca5334a4c199832d06f22a0403f928f25b94a4e94c836906f609e45888363050e2e949718ba92526032494c8369052e4ba47df8b9b242a1e643e192f5030a4bde124820106a54bd65408297061a0cac6da835325e301b47e352e1840a09ac7ab80c30cb24b848d15299a5324ba497892f386d60dea978cb5f15022c4494780c90642498a977d2e317494a669748279162203249478b5f15020c7c94c52eda19e44fc3aa518ba10e462a975c5e906563b9477485cb0cf94ba60b6828306f64b9e1a383491e8f0b2c09f8f46a5cb355c67f80d31b454b8e32d923125c33cc489852df8c2e1a3296ecd0324563a2296dc07f1a054b66112921aa3e7408c6e7463d8c7a47ca96bc0b9046d4b563cc80c90f860922969c10b05d14b4603d808103f217ec5bd52cf81b64976053921aa083410490d5221876e4882168c54324ba0b42966c5511f79)) (q (ReplayFast.packedGroup 6 0x36c66bf900691cf35fc482802706721ef41b6837b05161cbc7a685571f7219cc33b829b8206401c169829b240105ce01383390f7a0db41bd828b1afe2a4c98688e706c6032401388e90e5e3d34166835302e6080412787c51e8e1e6c8ea8aac91cf009c14d88e702e6480a3dec339004e33c43de8b1117522e941018d8386c603246d847bd867235fc6c18363004e33c410183590e4a405c8b1837b0f7a36cc3ca87b90eba47e493b4db3819247640a18297020a0b340e682d08f7b080c1ac8ba70f7a48c26c1c027067235fc58990171df60dec66c82971c0e07341664d7f867235fc1b68db31b062c4410180c906c6155c7dc87570cb21b541278f3d0f8a2d7c3cd8fbf242a2e6a6c1c3391afe36cc6c1820306b20db435f80c925ea218c99c820306c60d648a087bd8f2a040c3de514186c6475490a8b5d1f7e2e626c1c359161e188c91c886b0f76450419f8d82a2830db4482872f1e9a1afc2ab8fb90eae1ce42e986730d66218c2c48f330b5247847738b0706463efc5744db386da009c5668a93159603241b18db30aae3ee43ab86590daa093c79e87c5155a1e6c7df92729b670d8c064872f0d7e009c100833b06a60a6c14b82c1155a47543ca87991e6a1e1c8538abb1b6616a447350a78a86188439f4db38282029c06f848f11ce10bc9974d7f804e0ce467886bf214e080c1b180c9249635fc5d48ba51b634acc9184d7f81920d8c0138cf104061afc6bf82971b621e543cc8f350f8609240c2830f0daa36cc81a8ba69b670d6435f93389b630d640648203246205240a18ba70a46041431182d10e7e06148a088629aff33c41ac872501920d8c10191d926121e543cc810b239a1d743e1828d04920b846bf85a923fa193a6bfc20306c6093c32c86bf2686386442f8d7f1b6636c408d86230aa613f49968b8ca49703241b1820306d247643cc87c3049e458c5d4865b1749458e1b1836923b20324101872506b24c2408591cd06ee4c8a853cb1116262c3c1ac855106ce188c39c88631e6621c4966814723d22ba408286d5214d405e145837b06d2458c80b8a40a2c703249829265261133c699b8a9286734cc419c4ccd8f360d1219cc33922c60ce46788ccd004e492c146829719b2080c1b191d9251e1e5439283590eb9492e16685ad2495333619c8ccd22c70a241bd8efb868e401a666cefb01920d8c67882030672009c8b18ccd0f2a1e643cb87870f861f4c127865925620a5c166924b0b4e1a8c24780df01c202bc96a52b18f7203241018027251e1c941ac91fb0eba4b0c14682cd059e1fd409f8463091e12c496380e0999b0324918814323b22a0c082829700fe0b4499983110bb606a40348ccca2c73bec064836319e2080c19c8027068e0da4166924b23b2169c3cc87c3049e19641bb86a49df70ce46788b1116263bec3ca87b919b20a5c16682cf02b604fc8b191cf15fd458e057862904353bee9668ae9052e401a769c7970f1e04d2678d331004e0ce4549836301922b3c95887990f2e1f0c3e98ed326ba0d8c5198cf1155a0a5c1b482cd059e46cc1bd4ed3804e2a4c1b1833926ba009c5498363159e4ac43cd887b0f2e1f4c3cc87c30aa203248b18a33014e01fc67891e3155a123c14b82cd24961fd42d384630d462aec32c843f087a1d3c76987111df50ce699883389eb301fc5404d83a4ba087219ccd830672185c9af86bf24ba0324101836326c62ea47ac923105121e543cc87b90f0e1f0c10d80db0492056c0c292d0a6c70d6410e87b70f763ccc43581490a461cfa9afd25d26bd4d860fb81ff00d23e1a9afcd8306c6009c8b1935d85120dec1b48f30886310c41a952d580fe4b1c2588a6ea58729bc6788b4ca3b348c48ea8b608673497419c4cf18216061c18f92c286734cc419c8289004e360c35f91631eb2080c9a192d5004e458c7ac835904060d8c064934d06d233c406d87811e661efc0a4824f0a8a196425691d899e3032403f8cf115054d36064836305be4c843c0807f01b54cee3cc8e070f864cea7acc36317523d6454052d586c62e445378f59a46203247ac528fa57e4a3c96a516386c62b3c51980c925623d6603f935e8673360c97c837b068e0da41b1934d16be4afc5d4916302161e5c370832306723d629a6c02706c63cc41ac9163804e1afc9a683631e62080c06482df0f021edc06f8217091e056c165813f22c54d361b18f3104064d345af80c90646354c9308d9ca69b4d0c91fcb91233a2d326c1d25d26624d741448a4100fe4d3466c832b1aba343c6c1923ea6bf335406d535da69a0dea9add08f26b321ec3cd91e0a6af1cb48e34f5d830a0c3a3a4c5ad1eb9063e1b1836d0e4a0d6410192f51f721edc32c9277049e056c3e08749059906360c7818d21d94d560368116a6a70cac03f813ca6a3080c10b534f80ca02329a6c36d06d23362473c5570eb219cc33b88e6a69701fc52053498942038a9a3c5e70d194d16195813aa6870d64880900f23f54d062ec86fea67f0d741b28b60a5eb0d8c79987bf0292093c2a292f485bf3ccc16f923116c1429e14b90a6a67b176c37f533b830a092299cc6230e714bbe9778ba8a66f2b3c9838aca99e3381c918818519e14be61b6837aa50f4be45d44f31959e4ac47989286a39b1e543cc875d0f86473299ac1bf1d094cce14b82d125ee0c42998c36d2521) (q (ReplayFast.packedGroup 6 0xd641708623004e0cc419486c327873b9c7bd8eeaa6cf009c9b38adca783319c6da91c7160e216c0868e1885c32e9c587927506ce48c481a82030daa0b84984836906623d763ca87990eba1f0c1468f5d04914b569238b8f159a18945d25247a5aa188492352d5a5aa2b2a05ec16f01794ed69da8352a77316b432653af803a005c068475b86e2155c9dc86730eb5393e1a1828d1c9e092215bc3570f92218c15b93af1f9d4efe18d82e89ea70d5c7a9823b0f9a185c4348fcea77b3d341a98239276a1ae40b88588a7770d8c57f53b98aae162437886770eb509361b180c91e661efc90a81431736041437c83130eb6061432c824c817b02f411b46bb8d7612f415142b581e60ad29dbc29f061d3ff613b819706de3d5a177c3611ffa0bba6accd031ab2036475f42a18e620a841a953b58b0a008c15153b3a33a2c7a9d8cf3310e23e3a9d7c61702b642ba9d6d30717194eae90a91c717394ea68e38b54a74f1ab423a86a4a74b0cd41bd53a196722c7c3708add166a196c9d053a38ada19f29d0cecd25323b42173c6e105cd44b608681388fb344b43ec539f81864aca9c6c1f7271a07f243bc54f17390b9e1b0831d051e15448f490351ffe21dc06182010fa60b9c135539d863a2d829cdc6b30dfd4e6613e826ea5730dc495c539786d20cc41bd53958b9e162299fd33f15d20d8458950db86de065c13e8331272a1e6c43d91e922621b5432c90daa72b0cc413e83670aa2468c0a380c3020a4e4e9c78e64a7230d7c3e78f3305ca050c0c280c304d54e3e1a68d6c84cb19c48a9409f84ca027a9c6c04122994e2e3f0886f90de1ce27bdc5a91ef54dde0ae9376a7130c041355387808e4e162d38180a70735648098e42a7030c9c55042519e6621c4473834d1f1d0936128833f04994dfe36185e91dd63b949bec5a32631020e8619211091e020c5bc537b8b4e08fa9bcc7931035363e0de8d8ea6ef33dc3bd8e349bab0dac6ea4f8f86ce3e3a6eac2051ba948261af9208a6eb218c40d4dd59baa19ec7ab5373a27e433c3ad4fe39fc63ce29b8ca510636296a86bcd5d2026395269bc04d1a6d020e04191e2822304442a782e921ae051a9b7c28125e54db618f8325163d4dae2d186d2a6d3003400a808ca6cf009c59c930716694d960238d4aa6c70324588535f87160e14269535d808e01141654e81a69a3a045b0534d8dc21b9c5ce5343a59a2e9a96ecd5325ba367299cc48d076e12ca306c60d09194cde0858e14a6670194212532f802600240604027903a009a991c55106ce051a990c6cf0e894c3e0618d80a60b00f48e551a386ce468a977c4af0bde0ee421252ed88c214dc26c5071a0463f4267ac623196505ce0dc8cf482d70a5c916402782e605ac14b8027065a41c413e922ca5ab18a45c652d1815e038a964c52509cd4afe10580b521dd472605392be82d741c40b9837904fa4b44838817304fa47240b98f7500fe05aa8e4d07106f205cc140827d25aa009c96486231eea05ac1958d0f1dce025432991c90956499c72a808d08b201940358e91090e06d40188ee4a5ab05cc7ba92c2a5a32d7c5408f59261d4b3e03f8a7ea593009c556930f146549ce1db8553259141c6939832d20e14b1e2d48654a0e305cc7ba9070a57f03cc0a05071a4e60ccc18c817320e22d7c7ac8ba906ce154496686e102161e5c3cd87d310f64974175874f25620614897c659018609ba838d273066605ac03f802724e647e4199816b257e4b0c311912f20e23b2a961cb5d233a2e9a95fd2730666486c6818173210e019403492b38ce209ba958c0db19aa050a89bd13704dd4a8e1ce84d4a51f16a432752878bb61c0a93bd09b0f2949ce9798172a4cb055c0aa826c9aab42c46aa524b886a351291cd00f0e7148de2aa875aa45b486c901c1031afd480686b82e4a3fb0b2c3de817e843f1ce4807821ea3f32ab48ce8acea3ef16b432751cd833609ba828c73320a1458e33a86790b11450625a851f073a134a838c5a10bfe15dc3274d5584de45bc0ce80249a674a1c5af46138e6248da04fc09f0c25330603f8a5a8f8b330469980d301ae35520b9c81d02e51d56360875e8aff17ec8fb42bba11a421c0a0417382e6009c199832d06ea0de415d92ed0f8a41c4101857f06c64a3a2bfc20302e60ccc1ba832d0afe296c064807f25ea1e04967457f86b21c94101817306ea0ccc19692ed0e5e009c1ae9141251647543ca879902061d743e1828d049e0d4c32c8141013a083c7dc87550afe15dc951514186f248b2838c379065a0ccc83847c596222a4c52092910aae2c3c7dc86230bd23b2c0188ec88577009c0b9833306f20cb499087c519b2080c1b1807f251e0d64064934d1a060aec053908d02811f163e28a92a0e32ab49168a32a02f12d426c84d70a3e099a798c4bd0a793bee0828e4f830a0c32703c2971b671b3c8034db18f2e1e3c09c496f8912121c21a907092d725ac4b780249aff1ef472782ca9acf0d8c97742e1819248c481a87950f321d743e182e10491239e2a883671e6621c46b347c586c63cc23dec2cb0b620b3a19cc6d50a11063e666923082e720743de817311ce080c0c780c906c6155c7dc8659049e1f143cd9215257e3efc5cd418f867235fc3de817311ce03241ac872504060d8c0c787950eba0a346d8418f86c645040a48545031d) (ReplayFast.packedGroup 6 0x2ea20c6d10f1c85020e0b28027199a020c59a836725c62b74102802714a20dac13c8c530f460dec1a982f1163e01fc710415f817247aa041cccd171a1cb40b28027010608141b5827906a60dec6b38334810733345c6816501063dbc31b87410b52474c0c6832b00fe17a476983791a063b2404a8097082e107420591991c863ac475f8eb71d12057c0b08e4c9da717a403f92eb1a1e3b9432d8095083a2bfc24d8ede971b33340b28b8d06d609e41bd8027066a081462983531acf0bc43d14ba580e63e0a5c6c0831ace2e941bc8b8c974b05946b3818d06ae314c98385e910de212c9804b8d82ca020c0c6832b174a0d5c6668d0f012a4c1c2f48b8d26492e96983934a971b02fc9e084ab1aba035476f418da60e2902041c18d174a0d5c66681650d86020c102836b04f24ec4431881b0e72150c30b92271e95020e36192cf06ae29fc587836524ea154491887950f323cd43c3881b0e72036c2a18617014e020c5c64d9f828238dc11b49918192478a4c6c78101c114b61b29230831b3b4c7b787410b5233348e9872d02ca29fc1938ccd132226340b28027259e06341b4837b1b3e08141a986b505e214b26cfc55106ce2e3458792752462478c3cc878701b6029c21e81411c6e134411b8cf91fce367a769cccd1ede18dc3a085a923a62e34396816514fe09e41138233161e0ddc0a08365259e49d41a980f3064a15448f186b501d63b4c24a9249020a04345bc83b91732133c37d850484a30dbc1284d719ce6446480985991ade4bb2666c165261235c439687411ede009c4378ccd165935c60138b3515422cdc1ac8a510bd2212c592862310de2cb42178d7106f2314c6a24d7194a201fc1958d711a1e3b9404a8031083a4b12710cd03021647cc70a4d7194a201fc7738d29012a38846b880af24222c92710c13f20d637a40918e20a6134c2499c872d0e823dbc666886f15854ce69848acb02ca28cc2f48acd06ae1b0c4258abb26720de4629886f085e351456153399596059451985e9004e4e047728eeb0c0a3dec905530982ca009c984910f26724d340ae83791c854d369848f6f0e821cb4666886f14ed33362d48ccca673009c0b29309221e3dbc3a0872d26724d0e0ae9342a67316a40b2886f199a29da984c027269a4d6c0ae9309014e4ce29adca7f15021b0c31183791d973b3c7bd8ecaa69b009c9a690d782ba0cac86b534d94fe2a04361862306524f0a9a1c32b1ca94cfe1928e54a67305041bc8d6f1c854c261bc9382a1af435c72a8d6f25514b4e77391191ca94b0e1aa8213055e0a9c9c552ab82163b4e7698146a48f02bc5c646898cb21a2291fc23302810cee311833aa3f336a48ebc2471d11131e2638460a3ab154c8f851c985c6051a8c5d24725562b326b3cd671621438e02490029b0712ec29e4d33a65e4212432c5d910c933c63cb87d305c1336628e813c98231cac3ca473fa59a1e5c3e986e105c11cae10183550eb91ca62a1881a88a30d5c19dc6c30e710b9e321920e85c30a3c18d92d285bf0d5c39f42b7a2e205020b2c2b71ede185c3a086bf0e5a009c0b2828323a618dc9cb82df050616a41b582051e9a4ed41a986b50b12066c8b18f5685bf009c99f930927420a3c19482df174e2c4c5c880c90216476424d87990f2e1e1c3b5878f0fa6475c17480a7028203cc09c870f0d190b7e1949309051e4cfc013818d23164eb40648d8324620cec3ca87990f961e1c15c91c923ad05963a08f6f0e5a009c170816506d609f41bd831905ce0b7c567899f0c6a1cb47a685a90d7e1b147dd819b08a20804296d16304d911460138b3916c20a3c1af835508a2050407982b90f923ccc3eb852d1f7911465b0810b004e2ce4147835f06aa185c05384511ca230446a2811a85bf009c9d9802705be0b9e2d486510c160834828827101d639040a0800d20050b7e16f828f06ce042c96687970fa60ba48e3934c85bf21bc9d4418d966a2d749a1828f06ce1b8408590e282cb0b847b786170e821afc984933f004e0b9c5678b3913322674589939d06aa080c14780c923aa0b7c3ca87990f6e1f243ae87c32212086415c87290e56092405680a902ca03d40c642e7a6120b9c983918a85c33dbc30b87410e5a009c1b48331272e09f41708acf16722e9c58983550406032466c8b91015e475c3b6821c99b3009c59c832906aa471c9d58b9d0f2a1e5c28a810d0f721e3c88491c902710b8639685a905c24c1c4378b07199b35148e384350ca121be1b3935a85c316a4587927505c20d8c8d1828d0f320d4c3e1860f041e393c32880130036471c08c42ef8aa64ce48fa42e7804e2cd45ae828f05c31c9c0138acb161e49d459a835504060d8c66691a2834f0dbc0cb83670aa235b40d3830e856f009c1708283272e0adc5d48d67166e2d7c5888551051e0dac3d18d33030a030c370810b0896196417742b785064e5c01382e706d60dec9618cf1063208144378b610d860a3c0859391056d21be1ab82050f464ec40e78863046e449405f923e85cf4e5c9848cd90192042c6d4885f1c290b8601382e1159a2ea46b38b3716220d5486d836b04fa0b9c5af42e1804e0b8413e939710de33c69d98b3890df47e496180270c463b2c7bd86c31d9d0b869e2933f2612462c9b3828f19e21c941ac82e10c46080c3f086c310dd4f169b38cf10e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x272c4ee835506ca080c2a8809f06623ffc4fc409f8106288c2a88283139609f44ee820306ca287c32d89eb06aa1c9c04f89f9051e0d143f0875d0f3621f43e0874f2392092a04fc28304fa020c4f58a230aa2272c4ee820306ca287c32d872706d244c443a887910f61cac3e1879b051a092c77d81468107009c041836d013e05849d2837901060db404f8f7502c21cbc7a685570eae3ee43398677252e1b5432c824d0982130c27c936289874c7c6608f3d2695130658792751e7a2d72126d36d26e10586041872f06da3d342ab87571f7219cc33b92970cb2027c7ba82d51f7e09341bd82fd05ea0d4c260820109d615bc74484c31b524a2c0b087b2898711d423f8fe71d7e3adc68184a1098515be9b18b1117360d8c88e863a89d7083c91187790016004c0468da0849b0de404185570e5e0db47a687571f7219cc33b9297013e0934195832914a1093604f80831eea3efc2ab836d09821d5c397824d09f236d40b284ea89f3027c041928b26fe1eca275c09f01063dd42ab82d51f72030c23a847f263e3b5c76f8e9107ae130e03f9096849b3d645888b9b021a093428a878d027513069678b0f14fe2e6419592150a2a04346cd409f81060db404f9252880f042c926409f81061cbc1b68f4d0aae3ee42e98673252e027c041836d06f60ccc7ba8407042206bc260927526c61ecc3618ecf0d663b749b5839f1d623b2472185e70529130604f939701060db47ba85571f72174c32c84c10106155c7dc872f013e351423d8da88983020c397811b0e061ae41a98201266e352a203c08306da1cbc7a684070e823dbc35985a90749101e04f808306da0dec1999397080d110e1af8cf0880f020c7ba8557199a3ee42e980831eea1cbc6d493630f661b0c7678ecb1ece471c96a409f813e020c1b6925301063dbc3a085a90e5e0db47a686b3074b155c3978f452179027e04f808306da494a04fc09f1eea020a1cfc5b10da505d61b8912882cb3e6c181409f86f2020c1b68283013e009c0b28851074a020c0ba85f92012130c2e987510e5e19cc7a68407083212147a2839e874b49d49b187b30d860ca47758f7b1dba3b9c8c5842f0956116a0bac0830ea21cbc7a285d31e9a19cc0ba86b7073f162421b86b91c5d05d60ba80830e5e36ec6da87171b7e3dec26084cf0b6236f429e8d791b2a10bc156918b16690596041836d004e0a0c04f872f074a21443a885d3073e059427581d903e2181c2fe84c30ae616842d29275251a12842218f0f1e321c6476f44438ea21cbc1b68f4d088612cc23391550a7a02d405d84f9097a01e401244eb81061cbc0ba9275251a12842f38f15238e12ca0b2c4eb0a7a184421b820f06a6059407d8d3102810e7e381909d073d0e96041836d004e1cbc7a68fbf0dee14844288751073e181c2fe84c324ea4a34250851d1e1e15bc1d244c39b7236d438c8dbe874b12cc23386b7074a168c2d09216873f14840ba9275251a179c28e8f1c82eb36e46dd871b1b69027e041855713321cbc1b682831f7219cc2e9809f06a61ae423184bf073e009c2fc8174897f0cc419982a2873f388404185571f7211ec2e984750506009c6668fbf073e05d2231d3af109616221cfc027018614842fe86070b4216941cf8463097e462c6ad8f1701b234a225fcb0f17322de42618363021a0204958439f88b649820bac08306da0a0c66683310e5e155c7dc809f06063efc16a835301da1ae423d847f0ba611d433993af035e05d41e484bf08521a2491a81e300ca3b742c490051ad20e7c2d587490fe2130c8c5849b1cfa32c45c793bb15764b0c59247499d22425c76b44c3a48e2b2a25fc4c30a7a050425f9333200905d623d847f010619cc9d785211c42014c0fd87490b3239442d881751ad2393476987f101b22e3466f8d171a4613845cc4ed39a1e3b5c7728ed505da3b82728c5890022060a726c45b200538860329315011d36be0398f869b3f16640c185ad08b5363e0698d629acf48fc7b74d31801a006c6984d4b96aa2ba49219214999b0db439789990aae3ee43ab809f0e0905be0b792d6998b0f7484b40ed860a03b25d3d2ad1b692e366938d1f0d0e34a24cfcd4b221606024cdc5a72631266600d801501a11ade7a286b70a79214688d808290973fd400f80d08f67032456e478b998a070c6c747859b0e36bc0e08cc48f0736646c381b51b5d1a2623f84750841110e2ab846d1f7103b607681658d720a8a088c35f0221058636185e91d9e4df476440ab86aa3942041c083174e05945c6884b23a62e4424d8f6f0c2e1d043968a831336267c0138b3900fe0c94055820504f20dac1a98d9f051a029c05c80e30f021e2c428810916c20a7482b85e90d11042608593908157009c59c8a83064a01fc24d8999133a2c4c1b180c923c6038429585230f021e0c3c28f3310061e3c3d98143088611240848107006a029c055800702821f9c079813d064a17a428e81cb02c241ba425c08317522e345d38165150601fc425820504f20dac681815f25c20232425c02716722a0c192807f06ae2c4c1b180c9199a0da498f85e90d86212c5c880bf06f2314c6d48d031fce3d4a666c02716720c945b091d9051e042c0c39200971b020c0b28b8d1ede185c013910f16722a0c567815d064a390c1bc92d2971b020c0138b39174e05945418acf2226) (ReplayFast.packedGroup 6 0x1334167920503054b8e0918bfea5ab4b549268c7ca5af319c3888cbc98d711b463552d380824b4c94652d587b2491e9238c5aa5a70f247e852cf906e08ea964c1eb03c6312294fc06b251a0f246a1528d83c607ac624928d03ce078c0e881af253d4b0e62b806318554b06136885ea5631c443878c5aa53f4a7c61452ad987e1c44628529f8f4e30fc6e68c130e5e1c44628871b188e431c2798c431e0e1c02946c1e703c607ac3f38c49187e1c5c627871b188e132c620859120de133c01c8bf8a517175462652758e661cc40a983850b661622922c7170e364912924cc65249249b63848c5b24a7132c631524d8e3649263878c64a48b4914923c711193d491626587111971490e62f918718b148fe63f8c6f07a22f0a918c4970c423de2913d227144a18a450852278c4a188c509521780c2138c1da52118586404a906cf91240311946a251eb869a4e228efc65b1f5d476625180c923b147761ac86231ef147662a5854123a147262a58f78a353042c7de831b1b614666017859720dd465e20d91a89de30b149b24d139a263bc468b4f0785aa413a77ccef91a4604c46694ef9826604b46f34ce9a5fa06dc0d88ce89bdb0ab41578dec9de33bc41f38f069a27344c69183d11df1344e1e683db1a25464e11787f4a31708bc91e4fef8b923fba7d6c06921493b662a585611f5a47a268cce6b1a3206f476c51858882085454e517ba2f6281c2488a10a2f7127c24c8b6ca2eb12742518a00a2b30d241bd51558a36158a8a8c10b06be339a856d1750c9a1ccc85651358d161dac4134dc18c6a3702322c6450d961d12894c367211d44762a38eb58a1e157a757c06f22f51e2e75a84868f0b1e2c3c24ead86ca38fa176ceaf07d20f7475642b380ae0bb201bc0370565444e2d191968ceb19d494f511186ce477a82bd26520ad442e1aa9110a1e315448ac50d986aa43c27ffc3611ffd3de62a08f78a17b01d489a484ba166212c48c50b386ce3c2e2a48f0b0abd0f1e27883c6a14f21bc4a9509d86b21cea836c15521b13f9e29a84849f9f133422d4f9b89960b3a7bfc0c910953cee0398f3a9ecf03249364f598a6a14ec2444f538aa614023e3c5310f8d0f1e03a83c69e7b33ac2b04f0d8bba162275ad1f5078d280e28c851114053abe75783d11d6918562c482090c29340616192c099f714dc6ed4cf99a0233e41e78cfa9bb7376c26c4a7f94fe21ea785d0b31041006e00d800d01813bfe61f8c490e2e313a77dce27243a31245db81bb18513b4e1c38ecb8a6a14ec2414eb78a8214fc53942998a361de207ec00d053203f48fe4eb38b9e410a746c367148d36f625c8dbc9d0b020409d4e839132124444a45178a2e29aa73ec38b0b0a15ec37f85089cbb28542488a0a971b0d9c8ad47e1971a1f844d84e51824e3832726d16b13e9392e2d185a7059938ee71d8e831d6633fc7618e0d036620ca71fc54923b938c671d8e83036633fa717c571232538a694182cf059a054c07c4ddb9f260b4a6dfc3a9001e16226dec2991c7d36ee2b691848443152c11081449b2b275490489da9af3150429f8a129ad316942694d5b801600240684d4b9dfe3c2c1ee8d189a63110455a4ceb9efe051a673c54b0442051a670c04124f1333639782971cb932c66588ccd198206d40e08ce0999b32c40e181b919c1330667281bb1c5132c66588cc1036206f46704cc19d1a06cc6854cb19c9638c40db8ce6971b127c24889b296f316dc2f64b35966a39fc74281c319d52cd659a8d01037233da59ac1bb036e3a9227ac4f508f92bc624f8b6e95973d34922835294ff201c2b048a18c8612b4906487d8bd61c8a428cf7f0291212e1b1915a8fe3127c24c8af08fc3126453047c78a6e12323d9c71d19fe04b46ed47799c1a33fc0908dda8ebb201c2b1471d9d4633dc0978dd68e331464040849f07e513ae314835922a1090e1b18242849b124c9a3409f813e09347ba85571f7219cc33b84ea8d130d8c8f044eb86da1d5c36a8fb90cb21cbc04189eb1142287c4db89dd252e0c9451083630e4a0d5c27589f9051e1f1c836820104061f441a989cb1e6a1ae472d9205141e1b0c85344eb944227ac1b687570daa3efc50b854f0bd21b0c38e885510ae203c79a810d0a2a130e964881a849b020c4f580831446093427583690d12027c04189b70e320dec26185e9040a1e8c43782fd05f60bc450b83530aa614e46558509076e181238cc0830d1213ac13c89dd0cb6027c4db832506f21c645108f6f0c6e4baa38cc55106ca0d5c63390e710ea21ec79a879b224a478450791c7142d13ae344809f010626dc4e5832509d61c645108751a21e181a38cc083013e26dc4e5815d09d6288488786f786f23952344c083143d181e0ae8e428adf3eec3a044f99ce63baa275c9eb136e444c4e544c38106287c51189dd0cb626dc2f48ecd1d92130642c85cb1e190d16170828f0e561f4219dc515021a36c48f0409f813e155c7dc86770ce63dd40418a1f13ba0cec4fc835d13d60a3c450836d0eae1b54397929714421c941ab86c305c21f4479a872b0eba3f3c4e582010c2e0a0c9de433b9f7e285c45089eb06da1d5c39793970506272c1aa8363252e288419d879323c1090e79987cf0fae050c12182e4813f027c126c083144627ac4fc816186c21cfa04fd39701060a0c13e8a2313d6)) (q (ReplayFast.packedGroup 6 0x74c77f4c199832317271ecc5d18c61c5462d42b38566014c0e68c42983f00bc7154bfd8e661cc41c38f0c85670acc71e42c9899a3e6a159c2b300a607340e98c488567014c15992750bb649141644bf58d0a3132164c053056649d42ed81cf24910ace02981cf039a30fc975805317fa0acc1648c9d024e307c3888cb9073f13cc96a42c980a60e7c16482b3025a049c6018bf500b21c44605439f8e621cb41cf4bfda5d631cc099812d17fa31b2976c71718a94bae02981cf25c54b56398872f25a94b8e38b8c66a5ab176c37e52b18e621cbc2774c3b8a6a0e140a985b30e6614ec4328c3b03c21c2461c526d8e621cbc9a05189879e4412729c1e1179113be2ec84ef0df9321e3848f288763163c62741e5809a0d440f241e18e621cb41d8405380a607846294c7f8e621cb46438709190a0ec6162839e83cb394c8c4823a83a30f24854923e80a707941d88c6700a61ccc398872f02a649b40e883870b1216c46538c7f09fa1bf263fc70d195107460f283b124da49d461981d1035e31fc91f92b125a71cc439786fd0dfe137416a903ca4db49b41d881e51866319c02981af0e5e4ac42ec8c7f25a61c0416a909707920f6c2908c96a5a713cc0998c96a5630ec40f2926d18ce32a4398872d0e1a329c1cf82c9025a30120f2c34b03ca0dea94fc6df19794a369648c88a07b40f47f7526d876207445e181e5176d41563998731070e4e521d8c3b11c7940de023822f200538f60e88bcc80af0f7402b90368bbf1a7c2ef4c098b220fa482a43b19812319c02981af0e621cb439781530e221c5c65d85b1073e0b2499490310762485c1f490550fce1e9c93684f30e021bf416a85b50bb238f4617526d825a302a90bc7330a7614d463a8c69070e2192818c59118ed0ec60298c0918ce1c5c65d87310e5a0e7c16483b1025a2fda1d8c3dd00ae4ca40d785bb0e5e4b5c27983b10e01302663390311812485c38d92538e2e327290bc4d123ef04cc0968c02981340c463384cb099a30228bfc02900562f42604c717025a3022818cc672062132c0e88717179140c60e8871b178137ce0988bb09b271c447944c6b826630c261bc70924a64ac2029c1d1035e1cc41a5872f069e0c3461b81e500a62ee46158c5d182a16f46358c651b2640c462a917f1be6315c2ec81290e0e13bc62d517f8e621cbc862867f0bbe21348fb8c5e9be716f402a88390f4e3f5c6f9904ea06307445dc81e518ba364c02a87330a7614d40a983850b66219462b903724ea174c630853502a60e14399853b0b66219462b804d03a22ee40f28c5d1b2606bc8bf903118c545fe2de858f0e2a35cc2f68c5b18b21a048c48c5ea06304a42658c5a9b270fa41ee8c5518ae176493a4c6b83a2014c5dc8c15186e079462e8c6b0e12318c8b8812117f531ae61b81e500a6317461581af182a40c43d388390b7a07445dc823118d6317c1f78d9298d730dc0f2805318ba30ac0d78c1520621ea47b681d1177208c41178c5f17b245fc62a8c6b07e249b2635c58d1856305481887a710721b542de929f0bda31ac8fbc68118c145fe014858d22fd414e220839680a730dc0f2805320a6306438880528bbf1ccc39685de98d7175493a8c6aa0a707940e8871117853086399872d0cfe1a045e285df846247da029cc3703ca0d3c1a5830d03a21cc439780530bbe4d045e545df984217642ef4c21870e1ccc398872f02a616242d88c1920a61c1c2778c20a0a71c5c65c4c218e6214d439785390dfe140a60cc1271839303e277870680a70d3c1a5830d03a2014c6074c1787ba0fa46344c0f8e621cbc60786ff1795303e09387310e5e1bfc610405383a2014c5da8127181d014e0e880530ba62f2c2efc1271841014e0e88053186e07941a7834b061a1cbc2ef921705b22ecc60e870118320f742da85350a72137428083b30fe63db438b8c1f0996414c60b52178b6a07940e881af0a6a14e40c987ad0fee485c26e8501251a30640938bbca51b07441d9928d07ba307491f8123099a3012946c1d117862ecc1e78123177613345d852178e5e1c027fbc127178530de1a7834b061a07440d785350a7207f4921928d0b6a17c42e585cf0a1232f4029834b069e0c3461f8c4306a20d2c136872f1fee303c61b82dd09c64b3c5ad865b16ad3fde7fb87ad0fee485c60952cf95ce1b7c57752c998ee0f445e6528d82a60d3c1a5830d03a207f42d392430e661cc493a85890a6a14e41c38509069e0d2c18692c9251a4b3c9698bcb190e0f4463a52d38e5e24dc16d82e318294b3e5da8c2f07a230b2964c387069e0d2c18681af07924a7c61e85350a720e1c284872f197a0b6c49bc9490dbe24da94fcc2b182a315c4198c64a51b14d429c83870a120d3c1a5830d0e5e24bc4a989630dda319461d82d91841490e398872f262d0746398834b0e5e0d3c0e881e303ce4a3496492d3061a4a7c9a09243069e0d2c18685350e5e14e42808700a48701041a790c725aa16cc26584cd059e060c9218c5725c63062921d0c725aa133426583c906a20f54975924318b2185c96752eb8e2e30240918c1ea5ab4b541e78c1718aa1c5c639812317fb133c5fe52d598ae30640918bff0e2e133c642529fa5924a341e481e7253e4b5497592ed25fa1c4462b52fd879e1c4462a52ed990e0f3c63a52eb80820d3c2d983a90996) (q (ReplayFast.packedGroup 6 0x2fbc8d78bd90e2e2f825f7cc5f0e2e328a5f2c053195e46bc5f24bd18b22166c653439f809623642d38053073e46bc3be8c4a91b3169c00180530e661cc43978153087629844638a750a3e162453685cd253d219e02c8c948fbf08bc08f43af806a414a1cfc05317c646ac5eb405b80b230041d787ab0006014c29c84d9265216c41cf805b18090ebe029843b087a301c8d78bd0873f1cbc5308a750a3e29b487d86df1815016e399872d0b76016c5e880990cfe1a1c3268c0680b7014c3be8bf880b3016402d850b0fbd016e02c850b11b1016602d8059075e4b8a02dcc3700b632a464b83af00a61cc41a5872f069e0e7c2b686fd0dfe13cc60e830d10ce38b45e14867824e31721cfcc3700b632a41d78c5d192e016402987330e6231b402588670bb60e7c7fa8c1d18423fda433cc5d0006014c6198867108e2f0a433c1b725a6174c652886717de049c60e84f319c303a469c4c6d8d7e326202ccce12062016260ac5bb1ba518b6029853b0a6a14e42ef862c80b33bfc1d7800300a632ec71b805918ee319c606803920de1f9c3d3812d179a409c61188291c5a30f202cc0531c6e16ec1d78c3700062ecc6328c5517f600e483787e71fae31b402c92d5182a137403083b298db16ec1d5800300a60d2c397834f258630ac1d981bb09ba2ee4380902706192ece02981c303722ecc4238bb49767014c71b8c6d17962ec402c8123176531b60298e2c875f30dc65e8c6d075d3c36398872f0bb60bf437f4c6d83c214e463684d8993f1fcc7b68f0c98db016c00180530e621cbc6fb82c31ade162c2b685ad066a1bf417e84dd108e31b46378bc3194630cc0178fef0fe631247b6822f072e11045f04c6d979a30f40dd92d298073e9c2f643af986e0eac00180530e6214d4397853918da327c0f08c9d075e300c6fb856d0dfa3eac37f43af87561cc429c872f0a6a3d0c1d78c30993314e426c462d99321df4316505598661b541a5834f18ba0c3c0db82db14b9096e399872f04b648aa813c041083640b27d3cbcd1f3706ec61e4c47845e2fa261bcce1188e30da786ccbb18ee46246064df7809637da77fc7df1939396662f81c3178938b6020841b21f9338602d8caa988f078436a92d6986f016c60c4c218836024a60cccab182f1c2465d4c0f8266311a02dc05b08322f7e3ef88d98a72134a424c1b720bd1f7e0298e37265118b62208bde80b7016c00180530e5a1cbc3168c530bbe1a843ef8fa7109229ac5348a6714c2196c310901118692126396807f1412281c50086211965210e5358a670cb628ea316c0530b4e210c62680531b91016e0298bcd083a338429a83ab00a6169c421932a80070f2402d862d1f26000a421c5cb1cb11f7e3d580530a76177c8c584608f57014c29d845d235e116a316c62d0b4e0f2402986050c06172c3d591af247a08bc3ef8dfb0d511f7e02d800380064a323d5c0530a761eac3fa845d0d3611823d5c3510a76190c22f86a1047518b6316805b00060f24029923f0fea34dc9038f928c5b000c02d87a5079218b47c947a5982e2ef41e78bba8c5b000c02d80530f4a2ef41e7862d17751e96001805307d20f74634862d8fea481c69b438d89de3e4a02dc3c900a60252001c3c900b60e3400145e584ea3122277c0530a7646c48c9845e80b7016c1f8c2751955016e02d83f109db0fec27687110e1230dc0f08cba89db14d41c381530e6614ec2d9886519790fee398872f18da07442778c7483a31c443848c5503c231ca03ac6090d0218b2001c2751786179402d8bbb0a6a0e1c0a987330a7616cc4328bcb04ea2f0c00181d1177d000e1fd805b177649d429a838702a61ccc29d85b310ca2f2c5fe8bb5079216d4029827517861cbc03a883f0f4e17ac00181930dc223621fdc15300b62eec2d98bfd176a053c93a85d5178e14d41c387330a7621945e585b500a60f243fa804d04ea2f0c1a881d1177e0fec41b807504762f1442086090fbe1abc5e48e3709da2ee42658bb102622f020e8c3eb1782132c3848bc880eb49d42ea8bc71f2610e402987f5042216cc13a8bc306a20fec41b823b178a308483d405b82a61cc4399838700ea16242ea85b50a6a14ec4328bfd03a20f841f4859106fa0f241c68bbf176a2f2c5e3846f175e091c02d8bb7029e30842ef8bc50c12197c422884920ce1ebc3578191179206e40f08bb8871b014c813407583a20f841f283e90792014c0279027177d013e2d885ad0b220df4237838d009e01d403b806b17662ed45e08bc517922ebc2de846d178e182412387a525622f2a3d2c14f0d5e0b8c2b587af03290e362d8838d0a7246545e6877f80a6024a0e8c05304ea07445e183c9204d09d60a985a720a907461f383e3071a0f240298c8d192e07443bf87a5183a4ac4654909518660b8c1a8834b08da11bc652827517de091c0428a388f4b4ac4029835106960d3c18b8d8b06f23e323bfd2b11952078465386af0b360df41c6805300ea1e942788e2d216e16d42378c33194a2fbc0a78055048e210c16a81950f521eac833877f0c12328c8d78be101a6432a421c539108613620e8c07b0792014c1a8834b069e317460c81d100ea1e942788ca9216e177485e846f194a30cc13a8bef036e0b6c1238a3885671cc439785d9181d074e84a91791f21014e159815300a62ff42d881cf039a) (ReplayFast.packedGroup 6 0x13dc2858403073e070c53484ed005e0ebc8da8629188e28ba27bc1d10b1a00d4001815309ee070c2f688390f4e186463985b117fa485c4248c2c8c33000c01791b5026632742d8862c89ef014c62a8c5b18c61f9471b8bfa87f701740b392e2873f07442c6800300a60d3c62a83af073e2f621ccc5b70d0218242c6800300a620ec42285ed2342070c1cc8c2a809f07442c680031772013c41d85ed0e2e1c4438d8bc917662f02027cbbb03a2163400180530a723db41d78bad0efa16c4027850b09a5059e202825f0b6e074434086090b1a000c02983fb107620e47b687a709ee314c0f086eb02ce2eec5e483af220a2eb430c8bb08dd7014c1ccd07f1b15059e0f08f6d03a2163400180530732059c6168c39075e44145ea8bf70c3308bc90843998b6e0e640dd805503260b547b681d10006177c936919918e90fee0f0838703a2000c399853b0a6a054c2ef86190e2a32f443292b11e1a30c48d0804f07f518665e48cb923423c3461c45df83c2305a202c25f03a21a042c68035000631a46218bbd080a177c7b6883b234230bc7868c7e8bbf000c02983af17b608bc7789013190a0b0c8828bfe880b16dc340858d0006014c1a78c570386431441d8f6d075e2f6c1cfc22f2406404a12fc035073e101420d8c7d04be1c6c62b440580821964029853b0a6a49e4246439f808201ac202877e809f2f04201804e873311bc5f5425f80a614e404b884709a5074662985df196503560e8921680bb00d463c8275191a017401a8c7904ea32341c387330a7614d40a985b110ca0784649871118b1017664887090e2a324c9588c8a80b301a4046403590ce31dc02c87ab0756014c399853b0e6214d43978153177e00d42d385cb0b1200446a3805d01aa19f424280b104be312c1a5872f08761e8c4bd40d58d2e314a02ec7330e5a1a3c326403598ee014c02e843b087a00d465191af17c100d606a8bbf18ee017421d843d006a01643d583ab0006014c29d853511860e7c6518be3186a08bc3be90370372404c2d88bf118be0b0c64f861880bb2efc63b80590f5601741cc8c4917ba328c2cb800304b630cc46490370fd22f821ccc05d00b21eac1d5800300a60e645b6842500824d3c46c4399977e017406a825b00b21eac5ee8035075614ec29a8687186a06ec0dc8bc518be1bac24240d580b21f7c5df405d977e01643d5805300ba0e648d788c317c220d406a8bce8fbf0eac29d8535090a035602980b1185200d402981bb01a90e6602e8bbf006a01643d583ab00a614ec29a86ad073e0e6441a87df206e2f540dd81b9175a1bac5ec47df80a62fac5e781bb0fbe2eba41ac3ab0a7614d48d34399875614ec29a8be1008e08bc801848480bb19fc5df8c7700b20eac00180530a7614d41cc86ad073e01746518c330b2e1fa63f483ae80bb14d429d8053075601645df839f18ee01746ff87e71eda3f5c41d80030e621cbc61e8fef09ba20d481992d6906b31dc2c885bb00062fcc3758c02873301643d588c318a5035641a8bb680bb017406a839897bb1ccc39693b897a3172c33e825f09092efe1d580591d95236602c88c9875614ec7f344a7887e035425348c38e661cb42d682310ca920d603281ec8dd7010441a461980ba42d21cfc0b109090e4e0e88c7480b7172c765403598ee01643d5837f0006014c39987310e5a1cbc0a980350072016c2cb83930b4e0e7c21d8a6114e6231c4618a75072e16243f385b50b9617342f78a710d06186465a86d70ebd0e7e1c985a700b6165c01a803901e601640018053073e4ca483781e10fce31647eb812d177e010420f902d1f2a306c4158c92873f03cc64c4393806a03cc29c918100b6165c01a803900b21eac1bf800300a61ccc398872d0e5e054c1c9839f191a10ec53988c7118629d41cb8a710c3216243f386830b6a1e9c652875f1fd6174c6198ca90dd6413a1cfc39300b601643d58053073e10ec3438a70873f16ec02d8597006a00e402c87ab06fe000c02987330e621cb4397815311921df41cf8bdd0d0211041d78c8f14e6231c4618a750fce18642c4875f0ba61b5c64948c980b231121c9c035000619fc1c9867f00b6165c01a803900b21eac1d5800300a61cc40a98c8d087629844638397084a1fac020884102fe084483d866319490e7e2cb85bb0bda20ec7b68e2b075e2f7202dc05900b632521c9c5bb21c1016e01a80f3265200d407980590f56000c29c84d90b62016c0a985350e6214ec399805300060eac2d883930a3e23045308a650b12125c533866909050e4e0f085b10756014c399853b0e6214d41a5872f069e0e4c36a839f119229f43708a59061e3fac241439f8daa1ccc398834b0e5e0d3c36f86e711b6297c1878feb1d950e4e2d887330e5a0e4c32a823118a21cbc87d8c4887271cbc65190fb1e51016e399872d0b76438433f864d196500d602c87ab0006014c397853900b638dc2698867072600d421e8a61118e29d41ca851f0fce3db45368a6f0f4e20ec36f88d917a20e7c2dd8099094626ca5e8c7330e621cb40a985a70b1217342f7864d1e5123660018bef11b20e7e3978ca925aa1c047838c328727219c029805b1c6e14e426980590f56000c1cf8bd117ca10ec1c98f6d107632ac5f7c5bb0d0e43125f2c05317ca37dc16185ad1ade2f8c1178c4a97cb014c71b8be5073e)))) (q (q (ReplayFast.packedGroup 6 0x46c4624402b891e00d4014825f00a6013429d85352376024a014c04f006a014c02e8029005609d42f291b1194500ae01a8053005500a6029803500ba013c014802b990246c4621402980b6123c01a8029071a0ff4072402982a600d42d98bfd00b630ec01a92750baa2fd40298d3701aa054c2d98bfd0bc207840158535070a1ccc29d886500b60b1402785b50006015401480870eea20f41d885ec81ab014c01a8d3700b60b1402e8bbd179209d41cf8bc280b7016c02e80d50bca310a06ac05b00ba310c01a85b3070a1ccc29d853502a62194956405b80ba013c01a85b3070a014c399853b0a6a054c8d88c8118be09d4432805a80bb013c01a927500a6314c8c991b1178a2f8c1bc8c5f00ba32b46e58e59036e328c2e88c3480bb317c2e585d300b7364c651402b809e014c06c8c4b235e2f5a014c5e1006a16cc029802b005246bc7948c070e2237dc62f4029806a16cc029802922fe37dc161404f80ba013c5db848f04be00d4029804d0a7614d49a78484809f123c01a9275009e09d402d404f806a123c02e838d0566039406a9275009e174c12c42b3882a2f3212cd2d71955035601a848f071a01742d983850e6614ec29a815310ca0ff42008bc101ca49345e1405d8c2e123c01a927500f6017406a8259071a17bc15942c397c22f9c3888bd884b3123c01a927504b209d42ea86a684b300d4247927500b600d424785b3070a1cc40a986630d4d035602e807b0c2e123c01a9275058603542f28393073210a412c43938d0631242e58c4c81ab017403d848f006a49d41c680e507261a0c0e884290baa03520e8c5cb03a10e4e02e8035091e0394029838d058649d42d9838502a60e4c13a83998b96013a1c9c07b0e6614ec29a842917fa219482a8ca88587017403d8617091e00d493a85e10d0e0964159c3b90851096601a85b30006014c29d85391f260e34533845f19fa3bc403b40e5806a16cc02680530a72469203bcdf709ad0176247803524ea014c02e841300ee175c0728259232613bc16182b31f3632aa161c68719550ace538843f17d1096601a927500ee175c02e83fd082616d40298d3700060964343858d03c217b441c8fd718863fcc6144259806a01742098c4883c301ec1a8834b1df633f2072c03500ba104c30b848f00a634dc90d91930d5903563438683194901de01a805d07fa013a02ec07b0c2e123c01a927500a634dc2d9800306a214ec1a5834f02a63e4c1c68fcf09960b3c02e82750bca2ff42ea86a70d0e3bec533405d806a132c247838d24ea013c2e585d318323142027c48f1d9500d6029804f091e017406a8d8b00ee101402e82751892054c02e80d517fa16c40299095006a09d4072807b009e123c3d5800303c210ec627825919fa0bf47f0425994c21c2421592b118a107860a9805d01aa2ff42d88c7325da017406a8053212a0bf41c940d580ba09d46558c770006039401a804f0d0e307c7b6883b234230f201ac05d04ea0e1c072804f091e1eac00180530e661cc40a981e1006a31c4651802f087a2f8c02380d5195a17542c485b1195e096461a81bb00aa312c81b822f17e205ec06b80870ee63db48828717180e0b0c62f4259806a017406a8cad00a601dc7e58c4a81ab00d46258035009e017406a8c3500a6362c32c848f07f5035601a804f03c231c421e8be300ba09d465180e5005e123c3d580030376170c5f89037189500d60f0804f091e1eac02991af118600d421e8bd6806b054c02e85ad04ea00d406a8c6e83c3013c24787ab03c231c44618c4083c3017413a804f091e1eac1cc80e5005e01ec02e8275009e123c12c842b0f56000c029872f0b223f343f38f6d0f4e20ec0f08a7505662f74253867f16f10ace0f0805d01ca0ebc61a85bd00aa064c16a86e105663ca21d7c05d02a62ff42d883f083c30174072804f091e1eac1d781c31186317c0f083f1a562321c657425980ba09d4072804f091e1eac00180530a7629841d788c3194606ec61a8d8b0bba01dc7e582590f150ebe02e827501ca054c6248c4b037616b45fe8c2881cb00d407282751886039401a8275177a39841088c690b4e013c24787ab0006014c399853b0a6a1cbc0a988c30efa32045ed859708760ebc3f5884107e219fc3418bd119050fc6399873120f6320c2e5869712e61622072c03500a603945de8041011a013c247853b0a6a46ea072c04f091e1eac07283f1178a230c5db43f187e22f7a253c387009e123c3d587330e62054c2d688c3251616221f8c06b0082014c1f843999946230c62440e580a603941cc44059f960fee12c8f5887e31024049439987320e1c399873102a62f0c5e385d50b1216c45e4839f8e121c545e592b117810e66027800300a61824341825f17862eec2c685b708762edc1cc8bad013237fc3f387eb10822034315839f175e0fc45da82591b150fc65dd837d029e06e43af8bb90d82394a1cfc683094d0e660278659091e1eac81b8f5884bf014c072c04101c9013e02e83f1009e017601a8c88809f013c02e846d196d074664d813318c1059e38a871b18c5013e02e81d10b1a178400180530c1216dc12f840502ce013c6208bb7187e33f41be8399024e304c607872f080613c453588bd2152298c83386e918a1013e02e8167080a097c2db81d10d02163400180530e5a013c1cc8f6d07f6) (ReplayFast.packedGroup 6 0x4c1c46844539ede050411a84530bcb0dd49424453a5020dea1fec0f303a23dbc2c085730ca20b7c00c801f01a21d042da8167027e0ff426786cf08a642349cb8f810aae154c28d8e0d0af6161437f810b126e3b0a229c54502ce15ec2b9918d0bfe4e5c28d92e5111a46a444943fd83a23dbc2c085730ca20b7c00c801f01a21d0400884b3011e114c3e2889485bf3dbc3a0857b0ae60e1c00c8011070a0a0c6b3823106f202340d484cf0bfe0ec46588427118107461c3801900220e1431f8f6f0e8219042f2814103a20a24140869f0d3a023421283fc83a31d047b786410bca05048b8863f02ce15ec00c81d126de0dec1b483fd0d0e0b7c84685fb26c11a1e3a085e50c57133c0a043fd8b6a15140b383fd08a7133c1d843fd912a238c4a68cdb11f107463a08f6f0bca05042da80190022133c1d881d1272e023416f88951182146c03f8cfe85bf0e1c1c284230d3646320e8c4cf07620b1c0798545070e0e1419a81d10bf6114a0e8c92f123a146c8d4416783a20a9416f862b02ce15cc1c38011070a007c2da8f6f0e82151431f864111d203040c18141099e0ec419489590d0e0a242fd9397084e24ec03d83fc8d2f1cbc84f44e187120e1432184e085bf18ac2b9801103a20a9416f88e903061a1c144869706520a2415289970ae616147c24697932e0a942b980230032161419886d31276045c361810b1c211a1e45280190022233c046868382ba01fc192862d99ca18661bc8ce285bf0744152862b0ae6004416f81810c590b7e3158287132e074415281670ae6161416f80031e8a151436986c306524d7c28591a912760cc475342df8c56074415288a5070a0e2c16f813f0c310b7e315828700460064008801f046e08fc1a882050c2e190c7a2890512d615141b180c90a861b0c0a4879305bd18b614382a5114a008c00c8011003e233c046862d027e08dc1028fc7120a41b406491c48c5b0e141c586198c321362315c083114918662b9858520921b4a0b3c8a501e615cc2c283850716059c15284d90da6050404185e58022007c31f90490181177e1c2838b09a90c7619689f282230a3c18e86e70221170e06487848b6b1cb47a242cf852e0cb416745b1852e0cb42cdc3690619163e06181448ad30d9478544f79e8a4d7c1c2838b09b2040c27b85690a3e13bc48e45698e5e24b42bd85850dfa4a7c49044f78006309c1c28c770b360e1c644872f0af6008c00c8585055e319c27b83c90a3e06ac37e87e7197a3f5c4158c23023a0bec7f98c3c89ef1cb427786c312bd13be1c38c89070a0064008808f259113b61c4838b197614f2270c0bf08c1129e24c856088a712bc210442b87120e148a5441584f23d2a209c97b21fe23ba202c0c91231100620089730c5223aa200c6210c4623921fec35f25550fee1b58fde876300441e48019011e0ec21f8c75d10d90ec61c283871a250ebe2aa853c873f0e1c1c585688733229c456862311090bb61c3838505d90e5e2a5835f1e790e4e1e4838d8af615cc2fe42f787d23452176ced71daa0f3c77242c98032004404742c386c64762159c42301aa108213ac28f277d097e061863a84b312ac44c41e586f23ac20f0c4a31131053e0a7855e83a322940b3c027124d053e2a485470a8a123c1c383891316120c336898109462272072c51b0abd03562fd808c812f1cbc8e340938a22254a043cfbd125d01462589234805f0fbc2c8802f072e3f940284077883a372202ec2f72191016e305860f04e1014e2b685770ca1014602880d707de021a026c5930bd900d61768cf880570d6431185410e7900a630593a30c99000e01580290006322c01a927500a634dc02d8c59058a324438a870b0099016e389871b009b324c2e68c8c8007017402d804d00a6000c71b802b23ee37ca03ac4e11845016e0268053006a34dc00182c51c6e2fec02d805d80a600d4208809480b704bc5dc404f98ce1c6c655404d80563282001c053006a00ac00185b31bee14e426b4003805600d4001840f1c7a00d4001840f082200ac027802b0099013e38b81671939000e029802b012a000c0278c6700a602540158bcd0266494a001c053006a1fd422983510b6620dc11d8095005649d42da800304ea172c2e685d10d42016c5dc8c5718be316c6308c6518560dfc304900b029e1fcc63185950d5e419a02dc34f069617342e8830f0e5e01740e8805b04f2210a02ec5350a7213fc5da8bcb177a2f0416d84df1685016e2e881b718d5013e62e804d992e04cc5e1402b8056014c01a8d37069e0b22015c03524ea00ac2ed8cbd0bbe00d493a802b0ba200a402987f5009a0794646402b805200d493a80530fea01340f2802b191a172c2098f930c0a190c354402b805600a402980350fea01340f28c931a6e0b143848c90809b014c01a8d3720821fd2015c03524ea17346558053006a00ac8d892750ba617640268c3d196e053c01a840d1f26014c69b82c524ea16d43fa8211009e00d4206805300061cb453481bb012a2f32027c439191232ec659837f0b1e182403a8755107d01360148c94805700d401480530fea07946224029806a014c026853b0a6a123c014802b082a467c049402b806a49d401585d9091e174c765402b8056013c926802b248e013e01480350b66014c29c809700ed00ae01480350056105c029804f1946)) (q (ReplayFast.packedGroup 6 0xe1434a8699097e12bc01a8962897f123c20080230d2212fc32c870a897f3dbc1764481895e258a238c15d1a7d1006200802307120e14238845b0d263afa01ac2c9006911c6256802288030e241c2848f0802116a215c0c91af91006011868f0c86185c247842b08a619641c38385080226ac4598541093e258c21086710a16101442544018046374443d879b080222b42968671122510066e8887b0f3621d479a80230a821cf41ac88850a5a19c446f43ad875a1004792870d1dc9100638487171dd90eb67758f2b0e223c8a1c9c401134223b4312897685e322d4463852711a9008e34b8022832b15ec2b98387003200441c284be804711c41c4838705e2065424280230aa626044d283670cb24d648984195832a11c42c0857307120e14240845b0b6a193a178c4710eba0652011c023032a11c42ef850b0cb20e241c281670946116c30b82bda26a158a134c33f066e0872011c65908e222cc898887b0f3622cc1c383890046154c24280c32345008e459857b004600642c286fd113a046436f810d1c4909760018238832b0bc4238857b0b0219f42ef8659032a059c2c085730c9a142c0f08c950ac61df4102857300220dac13c837b0472487c0f48180832b059c0f0839305e2059c2c0857b0cfa11c42ef8659070e3c1478a85bb032a3c6c15e825d1d7d06561c38f05048215ec1c485850dfa1bfc26e855309e60b541d684851c3a1fe413480610f5e065474a42bd992a0bb428585730712161438487111e323b7c3698f6b057a15147a0877d0ab50e4e0b384710dd20e4c1c383851dee3c141e78f148dd31274248897285e316042bd85b509020bc433e44bf8bfe48ba178c72d0b0215ec2b98023003216141b58f6f0ca2081413c835306f609ac17884bf20c913be4bd886f12cd11c637484710af6160433e865909de059a3b9c3c905921e12277c48f0efe12ac27787728eff1cb42c085730c9a1dfa3c2c7a5247d1d567a2872d05d9177e2ef84711e8a059c2ef875508e216d432c83b10b0215ec33e87730ae61934247877f85da1dd43be854b0ac11df6410882310e23cd4898841313551dd6001835104f208e23b9c5b5091e12ac7a2895b12be258c1a880030a924774471875f84f202fc11b47558e5e177c374c4711e89177e2c0857b0ae60e1c1c285df084610842ff81f103e61ba4979867c8bbf19640b383b10a96177c41088710eaa44c41b191be8bbf0ec44ad816707120e148f7894d08ba04fc2ef475d87120e1405f845c8eab21c47998167070e0e241c5854b028e0524898810501863d4c242855723c2262a1fdc27907f51c2e1b38fae83c31c2c24b81e08e9314448a8473f8a824542385c9730932229a0a7c14f0ac51bae480854b06c621442ae46e98aae0e1c00c8389003e3f74241466d8cda229c24f895a8cdb128c24e88948c8345ec24b917485ef0e1c1c282f71de60f3c1ee8d1085ef0e1c1c28eef05ee3c02315c511021a339a229c38700320e2400f85570cda12347ba80d087fb3f1441142ed8a8214fc4bb42df870a0e2c26c41a986d609f41bd83330352250c494835f02221cfc4c08555134906a60d48389070a123c251849d08ba22344498895027e04448b9889c8353146c75f8ec508ae18aa0b1c1d10b6a15140b382df23a6058c17681a9111223dc2518fbd056f3ccc12cc82122a906a60e882df23a6059c0d4816305da00642bd8f87003e03442c0820f0b6a1cb42b98387004600442c28259056e060c151835306da045c33e86ff090e471c25585210a36023c1d883771c750ade3a085b50a8a008c00c83fd022e0adc2298892856f0d8c06482b719aa0522229c10b0646386215bc363094603248f180df00f6029c15b81fa85db006400f80d10b02083c2da85450e5a008c4a188a7121623ac1af80c902921e5417683fd022e4bea176c94300461614151892906a60a3c1b6872b0e4e26920b1c1d11ede059c16f81a923a61d0435f85b50e5a4e5c1b48331003e16041078353052e0a3416a81af070e0064008845302c6023c22c83c905da190444683290e911b061b189908c83128c03d864111e6146c1948ee108363b7a320c4a30a8a4554410882710e21e1c87380e10aae1012176c019003e03441c388a7121624a406483291b32425c6d64163802215cc00f8581041e0d4c14b8183003203440d7854503f60c0c3208163114e23ac49483630192080c1aa832902922fb47ae4163802215cc0c183870d82223444283291caa3bb41768ed71a1e058c82646c189461514353d1550d0f20847998f668c832224479890b09460ca476f8457174d114e2f08641111223cc229890a8c83006400f80d10a8a190445388eb12520d8c064832902922fb460846418032007c068825888a70ca4251851b22aa217439142598af615cc2fe84390a8a16041c3845304b2155c33e848688a70d8c1c48385094603240a487990f0e3dc406f41a9803e474c2bd8573003200440bf828b0352034404685ff1c4e22e494e888087fb1d0439682bd06ea0d4a16fc1d11ede16d439685810ae6194416f83fd0282198411a84530af615cc00c838507161354343837b06da0da47c3864126c207d420f85fc8c8315ec2b98019002202342ff8cb10c811a1e00c857b0ae6008c008858506ea0d4c15184bf05e202342ff8e270aae190646d88b91102) (q (ReplayFast.packedGroup 6 0xd9c8f0851122cd05964108562829f00440b38389070a053c2a0853f0d2e05942a984ef017e1d7425584610a42192c1d8895e82cb00440b38023070e00641c4801f091a3d143aa80d11f8e000c3af414f82ce053c34b854b071620847998164871703940b3416582ce152c01180110896030c0e88279070e0e2c0a4814523460d7c08289490c763ff44c588db0aa61424195816505fa30fa0a7c167004616042bd8573070e0e242c28463091a121c2ab8553091e146c0a788211e660e6420280c910de24021ccc63b0dd501461b4805087270cb47cb438d8a92439a17bc36523bd0bb66d491d71d9907461b582791ead063e0e882ed02ce114c2a580e510463cd40c789ab103624b417b851b22a2252217bc011050e0c720c7c01102ce0744176854b01ca20844388f33031e08141b582871f1d063e01185810af615cc1c383890b0a118c243848d095e154c29083b1031e0d9c847895285db00440b384e105d90ace2a484a6832b0a249cb40938dd221b2028c32d0ee100460ca82f705663d14008801f0182486c028838d02ce0bb42a28051091e15844118f35095e154c049852107610e360b382ed0a8a123c1c985570aa6158441088231e663cd41c6873d06ae0d64470438d9356261c1b391e085ef06542c0857303a219447b7419585663d1402882f70aae154c29083b1032a258a17bc4ab00a10b7e2a0909c859349c40d981c11d3506562558553214d063e2298480806b3fec01a81b12669058e064917c81ab1c9c1b3818e8127238c4a690ff12bd021e14b832d200d014606a838521ee008c1c380d5090e030c1c484830aae021c962809302ce058c31f80510a1606544c3898b035315045c64195821a142c11085250a823edc36f89aa82c7008c1c383890906155c04392c5130221bc4d2409380460e1c1c4848301aa19fc16483850712116c09f85810ae6193c0438167032a0b7c0b1827d272e06a2043c0d50566059c04982c9014e0bdc44a866d1e8a1514043915502cd021e41380870f0e4a9447c4087804620844138f330f0e021c8b480df1182030c0cb939885ef0e3404981670af615cc33685fd05ed0e3606a82c900324212164c389070a1172049c0d505663d142a28389070a116c30b80930762142c31f81670592127c32142c9910a13dc456409382ce114c06a863f05660e241c288e312c6257c2a4854106b2116c7a286170e7a21b44038541070e0e2c2af850b01260e7c27d8f5281ab059c06a869901aa0e1c00c8011070a0b242008f031dea0e64048838c87330b24200839907a207c475d43d1870a0b242008ef5070e3c0c06a838d9a3a0f441c644018b0215cc20043998b0215cc1cc84018caa07443284399859203541c383851e063bd478883cf071b25344718011003e03046b08894859303540118617071a1a8c2ef82c8871b185c01183990d5203541c6439981aa15ec2b985fd01aa15ec2b982890c050b26471894d0c4a256a0bfc51b1d7103562c0857301aa19441648f6f02fd0bc61b58f6482ff16042b9865107263c5a06ac16708a60b2401185810ae60e1c00c8011070a074432a80d50846109428585fb02fe39ac17886a905023e7c68f81b31d290356008801901aa0a2404640d58022006406a839884c3098402e42f185e2152446d42c9870e008c24380c30712120c2ab85450592142c0b381e103a20bb48ad855f06ce208c4d58f3508250e6601186aa85930e141c384230842059c00c801101aa0782159c023070e0acc7654051870e00641c28051084617ec84342b38e5a1cbc1cc82b30762059c200848f0956238c4af82c912c5100639683990b021c2a1ccc4af095a0acc1d8872d12be238c2c085730caa25343148cb2859315248ee895a856714d42bd84010b6a0b2420c877d1bea0aca164c76708021cb42c08573059212b432742c985921d9c200838707120e142308c4b0ee610e41c28c41070e312462185970006008c00c85bb184a313401d86811aa206bc0e09197176d0b263b385b501861004247850b0e5a059c1c38389070a0b241cc878508c232046388ca3014e0f3c3bf47858b0215cc34f864e873310042558766859316d420087670186123c285872d02ce0e241c2861708c2029c16484b122ca0e62164c2c907120e143b3861708c2029c2da84010186123c2858167070e1e143bfd16511291d9e2da84010e5a16042b9838700220e1432a876719661df43c98289095e49e43bf479388021d9c01185810e5a15cc32a85b50efa1a923bfc785129a238c314895e8efb0d4429a834b0e5e008c2bd8573070e1064350837b0a42180c9cb81dd258239f23b3c5810e5a1c2e2b98655072632ca2dac535004645da27bc54106b213b63b3873c8803008c769425d86a20972011c02302cd0ace27b84ec806b39fc0da8ea4804700d42da85490802008c32c81d105da0aca374c80722a90ace53f9130806b19642da86e90046100444c867111120d9429f80351e161a641c3801900220e1428582b28dd316d42a484010046196424c867111fa0d943a6887b0f3614b234cce830932127c4a64691899e0b2a2dac02308a610044bd85b5006a3afc0118453080225ec01a8011003e0a1c45988ef018212640578d628c870b241c383851dee3c141e88d1e8bbf0b2417b45b5893222ca25fc08d19d100d60118453070e) (ReplayFast.packedGroup 6 0x30340f98121179900ee08e8ca1005e017c65e84cb182d00be08e8ca100be32f400682af179a00bc0eb8cab0076308c27885208077048460684cf182d00be6298c95055e2f340d58c7700be32f4399872d06222fa4017803b14c210ec65982330caa36441cc403b992a06ac1578bcd06222fa40178003184e31dc2cf803b00be32f4399853b0e5a10e422d82331b2232ac2dc8d510e1219fc9478cba805f0abc5e681ab0006309c63b859f0076017c65e800d03aa07bc61e8cab0b8e0e2421c802f1aa22fcc342847f196d0e2602f8cbd001a075461e85c703de32ac0d58c770e661cb41c4843b196608cc32a83998b5230621c4c003184e167c01d872d1ec62dbc6a882110cfe188c3298cb28623325463b853b014e036421e845d14010abe157800c835731dc00681ab19560fa4185cbcd055f411462941ab98ee0474650800d03562f341f181d9992a075e6c68c528357173c006853900d607cc852902909b1047608e8c7700be32f4006870f195606ac1f39091179906ae008805f197a04743878cab0b9e003439987310356162445f81d383de314a0d5c50b0a72168c269411d80be04742e781ab1979047602f8cbd023a06ae3878caa823b004400687330e6216942c48dbf023a416c1ff84ad03e632541f68bcc823b146c4aa405f801a4ac42ec90a91942308c02f8cab023a06ac1ff411d9942003408e81ab83e604a45e6411d8a7240a4269405fa152308c00692b11942000c613811d179a416461e81b50b7a017c0d583eb07ca325463b846d230e11bc65b8cb317e618243408247214506ae0018c27001a04745e69059187a06d42c990a918464ac4650871524da32ec16a901f024a1ea46068f6d09a206ac63b411da152308c958812919410036006804f98ce013c9218cbd0e1a1c4c65d81d71941013e63380030e621cb4397834f1956013c38b92d7194232ec0e986fe801b04740ec8c890bba00345e68c67024e04cc61183c719410766008811d02aa1ccc398830b195617442c482af03b2314a185cc67001a2f34188811d06164b5a08ec2d518ce000c613800d179a06f4016834b0e5e0d3c61e830f061a42a4644904f0f521e846f881331976328408e84f302d243ec2c98caa855f319c0018c27001a2f340de834f0b4616947258cbb25920abc5254311824e308a006c00d18a5075e00187310e5a0d3c348936a83a715b43489008823b000c61382af055a32ec2678c0c80d300440aa87330e620f641e68cab18ee17442d285888067000c61383d307b20f3464a8cab18ee37ec8c38be9006632ca006c1d3012a07c46558069001a32841f290a118ed0036034809503e232ac5e98c3d03a6319c0018c2706960d3c8498c0d1f921e7c3d38dcd18463f44006804318ee0f3c64490c709e20c3c08e4069812a07c46558bd3187a01a40e98c670006309c03580671912308c1e783d9105231dc65087a90f423f2404cc4cd181901a604c8c670006309c1a8853b069e06bc1d89313036230341658c3d055a4c14034860117d22024659823d08c2461463b41d38132319c0018c2703a606bc98981b1187a4c14034860110120e620e9cc670006309c1a781d3187a075c8e5803f181a0b2c6f741d38132074c65581f11b91074e63384010006309c63387310e5a1cbc1a781d3181a0b2c7e4879f0f4e373438b8c2319764b5c27990090ada1bf20e9cc67007e424c7e8806b1846440c644409998ce000c0e98311262632ac96b8011192a1ccc39883df187a055498290f50bb616245f48389196e16ac2db8685013231da1efc3df08031c6c65043df8006309c2c990c7191235cc65b83d58ba64b4a188c01103a6319c0018c270e661cc429c81f107aa30f40d888bf07be0c4465e85cd0b12168c6b44311987a319c1888c8907be32f42e692d287bf0d2c1a786d5061e3f521ead3050c020e22188cc6706960d3c81290c718460c4465e82dd14a9074e64a8c670006309c29d834b069e074c61e81b107aa07c42008c7707be0f2c6508c89204a431c6c88c23062232f4659845b05ba10ec52b4401992a074c1ea81f118ce000c6138c3d0362010c2008ca107a6115464444018b4a319c0018c2706960d3c26684cb21823e541658ded18460c4465e82dd14910f5665583d507d6322465090c725ad074e64a834b069e43d40eb840119560f541f583e11912328463b90c103a5100629d853520ea12221d8c1af0006309c2008c67037a06c41d84401802206bc0018c270e661cc429c8c53012a2f340e081b3195630f483a81550ba218045f98589205216941e88d8d09a50f4663b8cb30a76325422d80d707c610ec50043b1979a3eb461e439f835e000c6138d8d012a32ac0e08bcc873331dc6598003184e0d4429d8be9047a118410a8d30871332cc64a8003184e0d4429d845f17d208f421f821515690e1e0a084d509ae01242d7844f07510e16396835284370db491b41e1878242ea0c7c34d0595059e0ae821a82a300442d6918e829f0034810402382a21f5a00fc29711cd00662678740802300640a7818f114e00440b38389070a02fc3ae869708c2123c459864b06ce22b42a0911123be222200cc167029e226429f818f03c2004400c801f0046034434b91111165008e0b3814f113214fc0c781e1114e004401183870712112c24688890aae0d8c8ef88b28717)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9629f8b4f0a822d8c322893f07c62d943a08f6f0d8a0e921f1c86f16ad0f7e1db8f5282a308141358f4b02a208da1ebc20501660334052439189c60fda1c7c53f021a14441eb836306ce2bac7ba8b648327152429f89fb093215844118803104221c479984390e4e250449e8367028e468c89891e9018a031c0c98105020e030c32c86d50b7e2abc85d82ef015e0edc2168b470fba11142248391071e1ac430e90ec85bb12d480a4193a34614b47d1913080ab36c40a3402d805a06cc02a882f03250b6616e82d91d0d0b6e70982db1c05011600780170119004604d804500210f76367901726410f6e2e98f6f0c1604721ecc60b0baa02621d0c3a1017611721ebc54b19d61572008c0111cbd0f560088e2887a7004430a43d180224a0a1e7c01115950f36008856e81f3004407c43cb80221d6a1e3c0111aa90ece00891628537004414d43b1802225ba1cfc0110cc50e660088f46871300448584311802243ca185c01109490c260089250855f004437841ef8022415a0ecc011231d075e00890ea83ab004433241d3802245b20e0c0110c6106f600886c6835700447be416980223fe20a6c0111f7504760088742813300442c440258022009203ac5bd00aa06f42e28593037a00b43d487a1065205a2034c5410a9213b2030d0850281017e7a891e880af1cc439685390da616bc26a404d9dba135201dc03b009a2a743108aa2809b18a43118b2680772ca45528625167500de0478033807e0502017c003185230940d98bb6801b00cc00683b1005e4ca2006c02f006600ec655800d0006309c1578bcd036630f4629830920ea36341e88bf2805f00cc0d7803b1956000c613802f2306174461e81b3179a441c629402f802200bc644803b195600cc0d785a51f2a32f41d88c0d0006309c39987310a6a14e465084ff09be00dc4a785890ba230f40d98bcd008640b40928c22806f328401d8cab006606bc0178c8907b60f4c5e68c9500ee314a019c04d007632ac0178c89001a14d439785390066015c01b8ca107b62f340f990630a2e13fc2898b9c806f003401d8cab03a600ec655800d005e322402680570b4a14d439785391f2a32f401b8c230a12138c53e405798ee0f2c1e68c9503ae3282019c04d007632ac0178c89001a14d429c80330b9a490c03082ff0a02015c0344033809a00ec655802f1912003429a8539006613fc284805700ea00de8608bcd07ae0762019ccbd00be013401d8cab005e32240068033184600dc650811d03e62f34964812101310476006802f191200ec655804d00be32f4019803719420d2c1a786e114b20c5c2e88069a30601d201bcc23197a0d2c1a783db00d22f3461e831703e60b8c52c4033809a00ec655802f191200347d28c3d0dc2413c3d487a1006e32841ed8033179900de026803b195600bc644800d006e01d680e92c8806f000c01b8c2680bf00ec65584dd00c2017c65e40378996133465d803718190186398872f0b9a1bf202fc02f1912137426f85211941013601d8cab001a1cbc02684dd00be30f40ee92d5253e29aa02fc00d007632ac0e98011007632ac02f8cb70b96013426e802f1912000c61387330e621cbc45f8a6b0b12162c2d28c7721be1ea482782d50dda1c1c65e405f807632ac0178c890cb2015c62980752021015e01d8cab03a60032026c03b195600bc644800d009a017c65b85c100c21fe43d78057187a018c0c88c5303de01d6120853b0a6a1cbc42186a10905015e29a853900ad01867f783b3187a01847d28c2280bf0044026803b195600bc644800d0006309c39987310a6a14e42e581d3117e16242c585a518ee437c3f98fef187a015e7d28f0d0a11013601d8cab001a074c531403b8076328402f800d0006309c02681b5038230f482c8bcc809b00bc644803b19420f64006872f1e1a30f4969856d009a1c0416a82ff00ea40f2026c02f1912015c65b803b19420f640018c2718a616ec00685350a7213742808fef1f6601340168bcc80af00bc644803b19421cc429a872f0a72015c61e8f430076017c650405780ae017e3878cbc80af000c61381b507b20f5201dc03b055e2f3201dc00d00ae3c3461e803b005e32242dd8003184e00b41ee92d30ada174c65b804d1af64642026c003184e1ccc39687f30fee1e8441e881f009a084433f86810c9e32ca02bc03b005e322400685350a7232f41578bcd07ba015c611850909c620cc531811d1879015e0178c89055e2f341ee8003184e00b465e803b0b76164c2f0837f029a1cb4397805f187a015c0268c1903aa19fc16a81ab209e40f465987a90f5e1b7c36c87a10ad62e0c30d881e83ab00bc64483dd0006309c01685bb0b261cbc0ea83110dce0c2c8c88fd91fa50c4681e86df16950c2e10885e118320f740018c27005a16ec2c9837f029a1cb437386db23221fcc3fb87a120ce20f40b4861b009a0a94659867f1ef50756396872f17061b845a441ab8006309c399872d251e0844265829518ed017e0178c89001a1cbc17d805f023b0754629405f87ba29ac3708a54807700340018c2703820c2a017c00d0006309c29d85350a72017c017803b195606d40e08c53187a2f3487a8f9121a217748668503073e47d201dc02f076206bc29c85cf2052136429c918309ad00be006811d194200bc01d8cab0b9e409426691831846) (ReplayFast.packedGroup 6 0x4c4a01fc03f1b9d07c61b4839280ef07c403b430986920c222eac003184d0b5e12382d68b9f1cb494b433d867a393a1e3d265078d0ec62a983b087a70e7c1e945c786b247ea2e2c00324390b861af82e087330dc41cc430986a20c222e0c55507c61d5a2dec5550b6b0db41f240718b7a166c18886450c7e122439691c70b6a0e7425590f71cce02fc05a863500e214c42ab85c1094616f42cd839d0956399c31a861721ee029c244852322aa20844118f3310e21ee47de85c514fa28d413491e08b8b468c89891e910de030c32c86d514b236040a68099053e1af22e0ca7910de2a1a2dac59b0b7a191431f85230a3614842e2856310423ccc7de83b90b6a17022e2c49f0946299a2e0c605012a290c51d85e7010234822dac51b0a42025424485c114c629541c585b514d517060408d228b7b166c244853f0a4616f43f08a610a32158c4108f3310e20ee451e85c106ce3dd453a45c19f7a295c396814923c2051c0618a6d020a35147df843514ea44c48f486590daa07841e645bd8b3614fc24485bd14da21bc53a836d0aae0f922dec53f0b36122439684b50a3e351480c9015086a29d437a811c8b7312d428f83de87cb0f947dc45b59f5219ec1f682ae8b3715042da8a890b3621bc53d45b58a82166c53d850f13760db408685b51042158c2519291150916d62a0859b14f626ec29285231e66203c1dc84e7252a29122cdc5411d6e166c544859fa0320b322cdc0971d6d164e25191548b0312e426a42e7840a0b9a280c51b00d113be0ab81590e5e0db41a9437386e60d4a244c4890b36164c2c1857d02aa005c010815306ea0ddc1b58369252615cc9d7867d027e140408b84ef23f2160471181231bd513be1b584ee8b370db424445978a6e11dc27f459389120ddc00e458986ee12222c2c82722a916060aa8e911dd236d470c8247021623d22bdc08d24d1102620484868ae7055c0a98237003915be1dc80c90f1115ae0aa83770a2f30f47a6450182b2054c16543f781020fda27dcf69223910ae2a58fbc8817146c8b54345a34644bc89842e39a46387c0908de685b7152c28d82d98a82157a166c00d238d00be154872a803b0b3400e802f06d60da41b6857d002e00842c386ff05b6245c08b815505b20ccc17188d685b7161c017836d06d215f437f82cd002e008408b82da85c7061c0858e0285b71b840858e1285b30d1416c82db1c110b6617182d91cfd0d1675482d91c250b3600e802f06d205640a982cd11760ccc92f42cd82b2054c205834506ea0b32205c1531c850d161b4858706da15f437f81af128e055400b802102a60d140da92691da23b2436f9029022e24d4205841f0a090d160aa8e8881a30d64311849d1ef100761a2802f06da0dac1b48947002e008408b810b122e005c00e80d1085622ba1a2c02f09f600840178369002e045c1b5801d01a20db41ad857d0b0e1bfc1a2891b111e032419483751b390d160aa83450192365c6d382e31af90d16393888b11061b841a244fb86d20dac47a88f1002e008408b810b06d20dac47a831b06ea3822277c8f106d20dac47a80170042045c085831b06ea3862276c4b1244900be7a6800d09da00bc29a872d0e5e14e427d84ef0a821b0c495851b0a9221bc2af891f1042147c8f844fb805e15d42c38f4d0e5a1b4c62744ed9e9a1cb439789a71326003443790191305011608284ec805f00bc199837a805f14047a684fb1e9a0554022802e89f70cb427d450182b2054c92f44fb9176161c397857d0dfe235c3708cbc89ef146c8a844ef92461b0c4c944ed82aa05642cd44e9801a3512270c36119e24b3226fd2a3027e3f02253c6bf057112966338f4c89131cb47a644818a464372237c08119b111b637c8fa888bf18bc7b7445d855e3e8222dc36f040a09c41a9829d053e054405980b90049115651186e113f1114e91389c7139a18844e7443b8876337470b812d1b8910ee21d8cd1024e377a21dc1230242341a135c27103b209aa21cc86f16cd104e0138a04880b02641ec85cb084110062a983b723810ffe95b821c87db08346e043a58a1a0e3e24f8562832719ec225406196ba27ec2a583a522aa20943c7882110e23ccc1c783191ece2bac7ba8b6506ce468c89891e923c2051c06186590daa2d5c08290bb03260f0c1db8b4f168e00342178519010213a409e8d2301e601821d2c93f091e27ec24c8b4f085e0e945b2872f06da446c2ab86771eea1d5c3398aeb0d6e0fb473c80bf155d0fa641680e0871f2d744fd83e9155e0fb45758f7516ca0ffc5a7849903260e3c5ab43ff96ba27ec1f48aaf07da2bac7ba8b6506ce0bc452e807f0a9624fc21783a522aa478c410882701863ccc4388787257e47840a3913123d2038c5ab81050cb21b5405381e1208e0504832908d01f22e9c6b78ce8874b10bc1b3854b091e127c5a383a5029247840618b570aa60edc32b43a58a963ccc3cd882110f644c432c92c516ae0e9475a43ed8a960d8c66d80c91ece080c5a787991e661f0c410824f22aa1964247849f168e10bc9628b57074a14448ad43e996ba152c4fd87ed15d63d9c799882122aa123c24c849f169e2d1c1cdc0bf07350f9e86c879487cb0f6c3ab43e38dea1bbc04c43b98a963d9a188c10122bd01c621784ab1f820e7424584b7097202640128311077201c48e085cb2665)) (q (ReplayFast.packedGroup 6 0x1d2c32c86d50b81113e2e6844586fe17fa1f9c0b5017600921bfc5a30b421d1204bc51b0033025c00c83f306fd0fd625a864e87e71c9c2a0856686ff025c00c859307e626141fa896511360df41bf863f12fe128c2b188270ffe1c644a884ab073a3bda1f9c09700320fcc9ab83f5112e0df41bf90190b8a252a1fac7270a7e159a1f9c09700320fcc2cf897487e7025c00c85490e4e0e0c1c0853f0fba20842ae84991155006604b859312fa006419486308033228c01389250032058449c40198032228c1b385510e4e0e0c1c0844507e61f742b5852f0ff61e5408281210a5a240c86d8553119a0fd4910895687eb0df41bf85eb07e90fce45184b5089e45cc26c8957059a12d42da896d132a125439683f30aa6351421a87fb022e3ccc37d83c126460414284444f828212d4024844f09ae16bc32185b5075226543968d45086a405437d81168c87496c166444f8a3e132c23b89950b6a113c27444458032228c1be837f0c8611142da89950e5a11dc36286cb1a8a10d402286fb078241842658de2803303cc00c88a3088b1c9c2a8856b0f2a468c1c083830fba1e3409e880106fa190c06980d7088a25b200cc8a301e615440818925235224e432185b5132a1cb42a98d45086e047408a83c3003241ca321c0830c13471c21784ad0e62003427681530a3e0e748b042d988fa142204bc59305b2025c4ca897d07c626722e7c51f202911de0a090170e890f7637c847725710d0608183dd0281025e2e783410a7e164c16c80970e5a0f8c32140978a7e26a404b89748683173c2c982d90cae26a4455856722a20d044a2915b08da182232bc5cf07c622c41be837f0a96159c2af88270ffe1c644b083b70a3e31ea23bc4770a11193e28f84d68c87471c4bc45cf8b260b644c4864513090b662e782d912f9173e16c899d0b9e4cc44c745cf8e5e173c8e385b48b9f1cbc4518027124a173c8e3896c8acf0e0c1c0854b0acd171624f87190ac61ff441242d98a960b622dac5410a8625b216cc38107061c942a087db10460b622c9c10d0b2513ee2a084fb1035164e2da837f0706151c2728813104a205c3ce88150ffe051c90483410b8a14fc2a0814706c64c8c0a2864312f226a431f88b10b26268a321c0c306fa0dfc32187190c8a24444ba895d0aae3dda322c5570809190e44b8891115619140e945b590de26742a785b5102e1e7445192151eea240a318c925004e228a30ec18705d518561e1808e8c1b07ec1bc81f88b9f0d5c2e745c587060dfc2e243f386fa0dfc04083f28c13032448845db8aa21f722eac6170d7e1d122e7c37d0702126c31087e3224917162b5881109c914be1c183810a5e1e740a345c1a0c24b122dec6f9202916d61c1837f021a13922c4c07f064a04f2142c28502e217dc0ff4587845217122c1d21b020648b411482ca8afb1afc391457b905a45a22bad3210d9e49022b9cee51a4e06dc74d448b840a0a7411c85db008e00921f6c11d09b10f165788b8e862310bc32283110e5a14f4245829b07da12e402281c1257e4cb41e2802486bb0d7488a42b38a860aca2b5c38107061f6a283c2771cc908563b587b50f0e17a403f91690656420c10a81ca89df14fc159441388262c8a098c131199d1176025938488b74b7c3a2406380c6141a1f2c60b0c19078e0f181ec801f003c1f24405801e16d21f1c00f0b790f6e00785c08023003c00843d9801e11721e9c00f07b10f3600783e28797003c20243b3801e0f6a1d8c00f08b50e7e00783d28733003c1e640f9801e03e21c4c00f0b9d0abe00783ca8537003c1d94247801e0a6a0ebc00f07610756007839e83a7003c1cc41c1801e0e220dec00f055d06ae00781d682af003c0ea4155801e074a0a9c00f0381053600781bc823b003c0d54117801e053204cc00f023901160078098804b003c012401da0d21d0200bc15d2215003e00e81af008a0554007801702a615ea010c125025e335a00ec04502a6055c123801d046e04fc00b8021272e314c6ee81171e9a38541ba81231d5512261b28d64848f12244698045003a055c27788d70ad6029c05f88cb10fe23141238499056615bc41088b706d64ec22b5c0450ae512fe34e8f6e872f14fc1cb41b399d23a4472a81b31a1d12960d88e9a88c73b9474881b51ca90b261ac90ff0c5240e203ac2c924e238cc0dd8e7a809f189c4184045808a01d41bc8155001e005c0a984bf009d011613e804485af152c0ac407586f21292022c2d7008a15f42ba83771e9a0de414185ff0ad6129403a85d485af0a1c02242478a8248ca022c5890b0615f42ba81550b0e118c1bc83770c1218544548883110e1c941ac84ef094a3d344578c3d05ae091c4478045199518561bb83790b1218547a688dd121e160c2ba8155187a175463381b1116e0a243278cf5121118562c385750b0615f42318377019218265f98f4c8a2f21c479985510c12051a252c3770949013e0aa83770a2e013c7a64075801e005c655808d00ea2f320acc4a323b9013e00683c90e5e15f40aa858702b2013c187830d0dfa13f49698c888673041419c4609a1ca47a2300c199019e09ba2efd20f0c2e3de2183c30706020d4a162c2c521f1177614e913a891712dc24545db84f63d2a135c36f069a0a7c13543c786de0f1a2cbc5330b2d08ae001822a8bb30d1c8f543938006) (q (ReplayFast.packedGroup 6 0x58c799848a82c714b49668ae6820f150416d882110463ccc4388f350a5a4c8c8f4881b020a1b540288ada809f05ac585852d1e66208427788a11711008e0b580231736020c0b58107009e46745aa404f8502009c5968ac321b629dc03f832502ba1b0c0279376820f2b0c1ac855102d6009c5968b0710c214b4064820301aa2e143ca8489051e1b0c2568f350cb22d5439c83690c2e05f41bc86a8804705ac011840906d6094413e8379020e15240b581c902b229e4195816b0a92056453c807f06b2343c04a81631e66084c9668b5682c715042a4882110c613bc2b0873d170e123c0b1421386ce1c9c28b88e7033a0a3484381e30fae35741098e5483930d9c2a08549158a28c4251807f1db215847d786d51042209c79987b526464b340828aab1a920c4c54f818506ae0c940e486812391041e0b58409173e128c083816b14f601fc5cf8ac71dbe343c04a84ab1712194c3128ee684a305ac2a480230b0a1504204825102b215048ce82db16ae208c18e8f3510362cba128c549158a128c2b088211e664b341288aaa8b0b05ac2048ac7173e05ac251859321b629ec10a85848b27046c99b8b5888131524034854106ce10240ac83591612218429680c9170e1e54799915b085e3cd441085190e7a15845ba8617091e4892204ca91260e2b12034cb0b260e2e7a011c16b00460a04034828905020de40b583670b26150420480c90b63146c8ad440982d628fc03f851b1a1e02541b3915b1e163b840618659108e10222c9c16b161629ec064807f263d058e1ce86171ccd041e2e0832b21b629ea034c36702c6041c2e085410a364674034410786320da4083835902fa0b6c1948821003e2b6a0bec3670e4e14b40648203206a1b547ae416382c62a42083c36706322b1c5858329040614b4064933b166101a68cd915a809f3b3c0be8e42804700642c982410cfe0d9c011811b0b6a17042a083591c2a042c499851b1e1638fc03486d70dba186c027402386ce0dac120867f0e4e0b5412885b10a820d6428d82db19ce3c2c71f80691042208c08386d70dba186c9d88f350cbe080440d8023108916c686d836b02d629ec28d807f0ce20dec7628d03108e40743554251958e16c416d832d04a22082303c54114b20b6c19988231f8a2c722e0d19d16b116d68ce8aaa8b632b1c54f83fd8a820ff416d45af9c861dec68145938b262c2c28d919d06ce150416d8ce71c7e2b9c41181050daa3cd4028859f90362b6a2c9c16b0b26046c70a852d02163ccc2458b588b2705ac1b2816306d2080c1b2872702d60c7429680c90f2a1e6481a8da90f861b5442d8249030a0c5c14680d50e560d645984163958e146c0b1448b90420b6a221c1ab09150c362218fbc837b333419681bd02f2493a145c51b1e1505ae145864502d50a2e145854b142d0a2e50b8a1b02d60c341458a190a82164c2cf88210ac2157c8f7848f14060e6c506459f8a8205ac88d865906c63ccc3df81471f7a04144fb82db10463cd440d89e90b6233340c292188b2705ac3228a170a960a2c50c89c914361504015886d100e0392186cf7513b50a2e998816b943a15440b589db05160c3450c913310f6201c2cf8a1b23a628348f78a16861b0a2c186904914350c361458a1d1142283450b85430aa2146c2af859310463f144f4428b82d6276c4e48203143a0d9c2d78a192266196c43a887919961f0c082824b030a181c4ed8a1d1432196c4e4872706d216c44f4872b051a0c3418b833110e60a2c76645af8b3e286c0b589db1392080c50e8551142e16bc4f483550c9e28742cf8a1b142e18fc506853f0aa2195c2cf8a1b0e8228740b589db142e16bc1b489c913d20d547b7862f0e5a080c1b387270fae0a344738353066205f43bb89b50a3605040ae84cf1ce916be31f8a0d0a7e17022cfc5af0b3e27a22d7ca1d0b5e28742da8a170a82154414b836911ce195e41080e48c9f3ffc4fb463182d20292303c10b13ed167e50b85410b3d069e14b832f034d05ae0b58a1d0c621cb44f4864f1392181c13e89b5221e05741bc933e8c0f1cb432789c913d2181c86d87511369193e1b5820504f21e8c3f6805d0c0d18c650b816b0c62286a321c0fb254518c62a089e90b3f206c79a859e8c0f27dc08d93368bb70dac10285c5a7624dd22dec15d0dee181a0b5ca1d0b7a16d48ce89f721b605aa2e0c51b0b270d9c8b58ce71c7e164c4fb45bd84f24bcc2dac32d0b5f46744fb459f90460b6c50b45938daa041402845678b2e35121dfc3b307a613fa1c0c50b0acd0df633983da84eb12d48ea41e5865a4bca0aac42f2425025e1db842f09564af200cc0970032079404b8155133a12d400c850b0a3a255c2de8097003214744ab8155133a155439784b50a7a142c49c835f02160c8c1f1836d132a1c941be80f30206249414786c306ae0ae43e487cf0fae09d410086d506a6457427f83bf1f050df604b8155133a0f8c4ca80190a3a255c2c988a283cb14544be4155812e006428e895706fa05544ca88a3004e24941c083290b6a0e740f28ed482ab025c45180970032207449287410d8a3dbc28a897d096a14744ab850b010605540b089390df640522c9c097004e12d439a80190707142c026c3f5009a40521c0d37507060e0439385da8ad712d4200842f254600447e04567a2ba47d2297c3b70e9a) (ReplayFast.packedGroup 6 0x2e82029c0231ede003c9cb874102d602940a0881d04a6020c2d480e31d7e0dac36284570bbe0c24116805284a7191401140e38e02029c189856f08ae18cc75e400f804602940a0816b06f2020c7b7823304a646bc00780e309462b1453c832b1caa11060ae844081c7020c0a080a7103a455441088271e661e1c071807f14fa293c9918329089b04846f044099df23b82129c0231ede1d0405281410466185c0b5808306ee0de4053872d04fa19841a9828d001e207487c825309462b145d08b09165e1c9c1b380ab840602aa129c56f161223fc56d8697161a128428d8de11caa3b8428b80f701ea132c06280c7000e3b543f38e46801f008c1bb800e814b008c0b580830e82133c05281a38a363b12052c16b00461d0409f84d1014a123c87b8408814b05ac041851b00461d0409f81a302d63dbc13e84c9099e1cb478780a5089a14f431b8472814b04fc0d1837902d6008c1b580831ede09f490d82530e82132426886c5020203ec8d98279099e16a4029905d0612070487480a484a7008c3a0816b04fa3dbc8d9836b0e5a03ac1a990511ebe094c12a85890c6f055404a45df8b3e152c8aa88211e664ec4342459f973a2cb40b08b548b1306cc5d38a590636293a239cf0f1ad6348c23980d31b71068e01181a306d20ddc1ba811b0e82133c7558e1502563b12189c54b08120adc2cf41a3827e03cc011816b001e068c2ef921b02aa146c189856310422094799878f07721a5c34643138946127c5ba41a38346008c007813f01e605ac20485df243645544118f6f0e82185c35f831301922a4457e8adb0d2e02bc86c41a382be05ac011800f23a6177c20481a301860c4a0d1c1a3027e486c0b58023001e474c2ef840901e618c434883bb1ede1d041bd863709a2133c08b8589084e444c6fc85f324d2161234bc32915b516262a5807b011216143608b0915fa2b6c8f7851b1d8e1622348c4b30a36148475c463181f618c408e45df973a2e649838b0686270adc1dc91a31619068e07d813f243605ac01191d30812003c396828306f2267c0418f6f0e82152c31b822709a2133c7af84c9022e390405281a30b0a177c18980670365177e36a85cd196201ec3608afd161a14fc76c458594f229f49838a3e814b04fc011872d023a4234052843708fa14f423984230a3618146a58d1914c510262ef84091731003e2ab800e8937453487c87448883207459743f98936179c28e824d0102161422083f88d1b11bc57946859f7a2d6a321c0b9004912e625c86428cdb02bc312821c8ccb01fc192813a8c3f191c31b80448bc7178c30f868c8cc7474c204465f9eae0c0c35c92868b8f403c42745bf8b7e171a32bc5410ac23da487f464f8bd20c9c3914173838605ca319cb0d0dc24b3a303c54b0ede0ee22efc4a3254117463988f98803300643b140078032001a2e3c0191031170600c90668b7f00643b045b58bce1c822d8c5a10fda081422581d10c6607742e8923b008a1cc402e459f9ece3ef45734595850e4be22c9c2030b8d161604093488943020425085e72616038a06ed1a319aa037228bc789234513de1b89290862b0c5425c81c085cf09ec17344ef817e0552245cc5306a510262518499170d093e1ab923081c300641ac8821104621c479a80e12261079600c835906ce15042b08faf1042208c4388f3501c347a484e873d0d5e16fc2ca861b106101a605f8414804701a40b5808300d2008c9988b9c80d3008c0b5806903ca093c7ba854b0a820dac5d084a302b215845648821104e081413c8f330f0e3ef45ad825114fa01fc07080e30186029c2258f4b046e054414f822a84a309e4128424f9eea2e8a0f2c069004605ac0f285410812122c1bc824f050613dc28d82db1042208c41388251e663cd43b5878f0772206c5848a3f15ce2b6c251908326a6333430b80f3044a088c8ff424f82d6093c2a582c302b22a42127c16b16122b141dc80c906c6080c3cc87c3261a093a245c541091613dc16d882110463ccc79a83b910362b9c56d832d199a0a5c2c1448b86da150427b81af06f64e5c3034409961a0b0c5d041e596162e7c0b1c3b909460ada034c02302c601a40b5933103c90e6e03f82b382ba338a0f2c54b056629f403f81e516b6042c7de831f0f2e1e3c28d813a83cb150414082db10463cd440d81e516650ace2a082810a3645445ad825186624bca0e4d2572139058e0118163039215040b5821381920d8c2d841c9a6622c320b1c02300d34cc45d1404f81920d8c03f91e2804705ac011804f1736020c0138b2d050e01a4583820506d60b9c5c285430b89041e33881d080d3009c596852d0f2a3cd440d854311422e12027c02302d6013c0348279040a0dac08393b110420722083c205173e4ec4251882109de158c5c48519017e10bc9098b7680d301a41b381c9020e2084413837905063ccc43887870a5a4c8c8d1816323d22c2451f81050186145c36a84a300fe01440718adb014e0c940a08fe9174d041e0e488211e66058c0e488211e6614b44118f350a820da4083832d0b3d07262a085490566158424784a3093e2e1c1cd8b74820f152441088231e66239c79a852d069a0a5c5848adb09460d5c2ef912515f9013e011816b050e013c102836b020e4ec42454107850e0b9c1b5820517124ec441084ee809f008c0b5804f020e)))) (q (q (ReplayFast.packedGroup 6 0xf2c28d81a880df362c058806f01411bde302859b0a361bdc2b180811042346c79985e70772290a383c59b0a9615844118f350e0e44f43038a448e0f181c51b46fd8c0e1c4476c8a468def181c51d46f1a0023e1c2eb90ba8ddb142c36a86ec87ef14641fb46ed8dda47a443d879b100e0ee43f885628ddb0f2c2b188211e660ee434b86eba2a22bba374c06700d641ca36ec1150db5165e2a983c108ca1a4c29e43dd8aa6121c242902f0a120f7437d85968db702cc09f85dd82261772161cb2915b20b0c59346d98932127c28d83cb22d62d0236bc6071f5e291a2b9ce891d9206d472144a5888236da231c4a3172506fe23184a5037206fc71941738ae605cc68781bb1d211b3e73586cf037e06c474946cf9db606d474546c7a112136a22ec45d04460afa252c4a51cf511362268e188d7b454451c46bb83da08da098c7b30e3a04cc09840918aa60edc25a9073035a4052020c20525c2024402092e88a5f181c746852e825733fc0958cd68c9b39b411f41a59ee644e486781a5227e4b2a114c553045243e429c86a508ce14f21f2c6a304760f9432644f189e20f0c842843a8b2f184433e45178aa6075c2cb8f310a2e121235bcedf10be049c70e46b1846e1a8c6fb46afa5c2421a351c23b0b5a08da350c1b3270e2cd2281c5390aa64054281800d06a514e629c86bb06a51a6629d92c500191a5e2a0853f160518561ef86151ea51a4e25d86bb0d2349fc022468d894612645804685822605a418345038d7613fc28183c31f05198e251849914e1190e24b82f68c6f15548a146339e6207022efc5cd2735120e21784ad0905170e03680a08b3f3afc6d480d71a0516267998871234641f4898458593ae282c17b8a068af7127c0b242999dbe37940968d1e816f0a6405b802486e71cbc10283728adf01b47c0452f8a96474228bc3c301650f762aa83dc894345cc76e83f485330a6401244738df61bcc7fa4457a70a34dc2134277840a09dc11b417382e615ca220d2291d7d0fa61f48562857f000c15f43cb893e12645b8431389660b1e32082c0858b02fc8e3815500190b0668f8d8f1b6d0a660b490ee84d7081413b816e84ab1f1c7a940b38166190a0ffc51f0a5d03ae102827b046d038e867913f0435029602e819f03561dd202dc0a725fd014e02e85d102ae09b2009c69b0c19003e011800f1ede18bc3a090490c7e05ac009828126de014c09f932f00360b1408c805b023e038c220405b8046003c31f904900a6006c99781190e823dbc009936f027e0a04317872d272e0ccc0bf809d01824cc401e80e30b3d014e011800f00260a049b78741209218fc0b5814122e20b1c02984cf04a9014e011800f0e82004c9b78141058e0a049cb84cf2662068c2cf401380a6008c0078f6f0c5e1d04824863f02d6004c02d813f265e006c93091af023e046405280e3160e03240ff40a58c7e18bc1bc91ad014a29dc2e18b06814b18fc18980a480b7004c0298023001e1d047b790490c7e05ac0a09171099e016c0758255834609aa075c027058e029202dd1710c5e18fc1bc83770d26016c0528b2d14ee2b0c5c2832502ba02bc6a040a5893229b4195851b1dc1016e247872d004e0b040a6849f09320d4c5b482551b01004e029848f0046003c7b7862f0e82412431f872d05124e5c009801b0cc205fc02d8521073217ec33486aa8027008c0078289272e014c2478f6f0c5e18e43a090490e5a05ac0a084d101d6133c02d837506a6083c911800b00261f140f9808f0d8a0f2c355405b85124e5c97c87011d8217c41cc40538046003c3a08f6f209218fc0b58053027e4cbc00d811900b60a049b782c5014a047c14c8441804e2cb453b839b15850a667b782810c5e038e1898298814b008c00787411ede014c02d936f058a0a0431f9049003618bc3969397066605fc04e80c1007a4cc407180a50b3d038e1408521073217ec0cd81f8814b0a0431780a503f2066c1cc405b8046003c31f904900a6006c9978119027e3dbc31787410cc2038c08f805b06261de48e18021095e3762189c52109964bbc1cc41ff9aea35f40908cc681c71cb4144939701c605fe1ba83331c89038e14493970c5e4be4380817f0a4220741cc85fb21f24e340ff85d71a9e1aaa02dc3790d3e10ea029c023001e1d04824863f02d605048b8805305024dbc16384cf01c6016c135cb2d14ee2b0c5c2825382ba02bc69f40e3804605040078741099e014c9b782c705024e5c02d93310b3d016e14081a280a7008c0a0800f0e8205ac02980e3099e4cc40d1805a82ff3b0434d8ebe81c70504029800f02d64e5c99880e3004e167a071c023001e050402993970e8241247b784cf26621c04075862f0e5a05ac0528ec106ea0d4c10792230016004c1cc86690d5612bc28d808f25c9029634d817e80a7008c00787411ede05ac144869f2662133c029805b973a29dc5838551009d014e28d8f0e801f008c0b580a50282003c02980831ede46bc02d866309462b1453c84411c85016e0118f6f0e8216a40b5808300a6003c0528141014e094c1b5837b1d7e115c40e9155066a209c07187870ca2037c061805a84a7008c0b5808300a602940a08645014e16142bd915481c7029c3968647045a45541a988271e9209aa029c00f004605ac041939700a6128c5ab854b1f7a1e6c43d8e770c8a) (ReplayFast.packedGroup 6 0x8bc1128075034a0c0c36e90ba82e30a0c0a0837902be05c43a084d10a3e109a0b8c141243616e428f863108ae01cc058ccb10e0d023629d80730d0900c614380110506121c6c583b70c8200c411782331ede0de40d986f680630a1c163401d803a187a014c5f7008900460ec8171263605c404681d908ea0044014820908fe11d416a870b06d202c401885f504ba075438486f3053f0a7c18b42d589821c2a104c01106b60762016c51f084500a61b692910e1d00460ec808d08f60d2c0ec847508fe02340b880b10aa600a4334801105aa08240d5802c84130da439886f30e12410a016c211274e180c2c585a7005a49a43f0402d9cd6347c74a8f050b9200b2008c1d908ea02340b883e90aa611ec0148669002206ac3988d8280230cd4334847f0aa64e9c30190290ae214142d38fc3109a0044821402983b211d423f808d02e20fa42a9903b073e0824396802904b908261ba870920861bec17c82090cf90fa61b6929107b7190475f4171811a07641df817087a73f1c8028236877f4e5c1ad417183b238840ec808d08f605c41a5c37b069635120b8c1d9011a11fc23a81710e16172c0f485f9044e08f42fd867c82e30764046847b0aa605c41df868f0bee075412e8d82877f05c42e581d9011a4e5c23a86410bfa141409f885f1bca38740908d1e82e307640469397019611fc23a855303f205c411383bf0d5a07541ba885f04561ae482143bfa0760e7a046c1d905060a1c046860509823efc1adc85f0b7102361bc81d9050602c4143847f08ea030c1ad807b012a019404681ed00861084285875d0cc60fa21adc1d908fe11d438581d908ea11fc14180b106b60a1c81d83790c820e7c16a8d1f1e2a3a54782817319890e7e23f8553109a217c821435b86f2076414180b1050e11fc23a8fbf044e0e7c21285b31962198c1ad439f9f7e0a1c1bec64106b71adc68f431384ba487c1bd42c386da0f6a151c3750b0d06d66c28da5036a365a11ec20924a9089e1b6837c83d70da42e841d983d60764113823d05460efc2cf42a39b424aec11d41f39d8e3a120f5c1d9044e0a8c34a868f0b3e07cc0f58f9c85470a8c0ec8669044e154c1618003046a05c4356839f08ce360a161c2a3044e4e5c0ec866926c20b0c0d5822d0e6204fc1ba83530d6a405a161c25d0eb61ab2151c22703b208ec11ec4af08ce13a211dc4411b5107661138553047a3c4c0ec85cb0cfa17f43998435076e121424782a283b308f481d8f13044e154c32c82c304760c4c7b7823503b20f4c1d9835b096a1b74284435b894a0d6c2f2833486b70dec01a835b00e21b5a189c2c3047602e411e822700520c4c789831d06d2060411c86db0dba0d34104922b087711cc18b4313844e08f42b9423b847a40ec789855304761d041898f6e847708f478982270052193411d834906f637dc0a042c3847a40ec7898227272e213421d8673272e154c3968f6f046a07641e981f90586145c817851f20e21422339c227047a4e5c2b9c4a50052097415144a589461264030919d172910ee2a98da120764e5c4268f1308763dbc1e981410e82133c86a443b9e2600a4326823b03ce456211ec553044e0db47df87570ce60dec1ed823d066a05e421d90890a0a168409f8fc28877089c7df836d0ce608f41ed837b066a05e4071872f054615cc33143bf812a41ac2dc42a38eb63afa11ec5530cee0db43ab867307120f6c36a822706f63efc19982a3047a17e42598ebe847b089c7df855306da1d5c36a86770ce60e241bd833305460f6c0b8823d077e214c75f83cd8b7212ca1dfc72f0c1a3afc161c4b308ce022479880b28547128c24c80610586152c186423d844e1cbc3ad84a4844f0a0c14382a31e26412c1138659047a08bc1df922b04b6492a1dfc28705060de40df866300e2146c30390b3148d08f62a98283050e0efc11e8f132436057c0c043bf850e40ec78980290e820c4e0a084cf096a0efa151c6730aa60db43ab83cd0e5e089c1a98313045e0a8c1bc813f0da20b4a151c22f05060a1c7df855306da1d5c37780e30e5e0cd41518e5b01da4da40d98f310cc6119c21d4313844e1cbc1b6835305060a1c90d85530eae03b418945d3896619043674227a5b2089a1d6c1a51f7e48aa113c22704120a1c141870d1e2640ec33e904b0ba63dbc1bc86d307591c36112835106920a1c141870d06251b3e30286ce862716e404a83128ebb06cc80d81be8e1b154c3ab8fbf23e613cc189870d0eb7119c6a24443833a110c1a9415186d609e422583fb02a2067436d43b184f20fec0ce83b0816f0fec89080b68eab01b47c147518ce21d44066844a8ea30edc2a9836b04f208142578671258a112c0e886990a6e033c1a984431f061ce435c82d88e87154c1b582050a7214f43a580cf08f607043a181d08e97154c22583fb0cf22e9483c85088e870a8439c4443853e067c22147399f064cf4284471d896a0132348c72d1a890bd617a8690875f1cbc1d744d3a112134a38dc4b509a914162d0937a877b0ef42e6850481e30d3407881688e33155495c44238852108c2d288588e271c4c3834715a2a22d4a389c49914e6293451e8a75227a15241b288630e2321c40ff470f8a3e1c361db855308524a6c93190768e17147c21447099ab6217c978806d1fda4c44802908a8353126406188a1078a)) (q (ReplayFast.packedGroup 6 0xdd405b828301c60edc2a99397096a147c2dc815f09fe03c4076808907323dbc1d983851b0208ac11d822d00260502044c4b5016e0edc2a9851f09fe16e40d6810502be0a0c2009397002242b4250825d027e18c46a2823f011207a4214848f08ce0bb405040f18e66492a05bc2cd016d038e14192ae816f190425982831d7d029637993b6814327641cb89d48063289c24b8a14802300441b587ed014200c410280b7017a0cd40528011020e00c205ec7ed06d609e4102863d062634040bb815701d607bc2d8926b0d5612bc00640b9889619ac1b58279040a02dc0a881ab066a1dd490f40b78ba2184c19a40a180221fb41b58031020e022e2ce8205039e066407590af01660a840d5403180221fb413c82050062022c04bd205017e1ac2045c03100221fb4036c36b04f2081405e806d240a02fc13b80030eca0702036c33304f2081405e864906d6112c1fd80b70bae073c150823d008900c6008827906d600c4067806d012e022a037c20503d60dac13c835300ba01bc0e886a30535025e10286af0d75022e03680310022023c102836b06a6033c06687ed04f2022c03783351ec208da047c27918a5022e06780cd0fda0dac13c820506a6017403781d108ea356203cc55306d609e4102831302ee070425e851f215901be05c80b3079e0a7419a406d802200c40678f7504f21fb49cb833304d6010403681e7011e42bc13b8e69027e0fd2020c20506d614e43968041070901b6008836b040a00c413581c1054209e49cb87ed066614e40678f750aa601b41db806f03a2066c0e781dd267a1ce48578353195632f400e8e69182d01be1db8475053617e4385406d802209e414f404188fa1d0a018c01107f61fb422585d700da38e413c836b0b7200c200ec72d003a3dba018c041006101b60088f7504f21fb41b582050a0e0ccc29c806d076e1d2c245406d80220fec3f6827903b600c6259859e805b368c06b8cfe802301bc008931b00610046016801100da12ac05f8d5880eb3efc0718173133606ca038c17308ba06ca016c06f00da0044200931b00de01b40088097076e12ac143802c80df00c40368283077d01b616680108063004420082cc8027022420d8f810c290046018806d063a004c008806f012a47cc1db931b2512211c12a406f80de01c403a84af08d213a203ac03100da0c74038885f00de4124008912b1d7e16e40d44071802600c4036831d0b3e123c96d807080df00c4036831d00de217c2dc829e80df0044895803100da0c742528013034a167c6d082ef096604fc29b807500de01c203ac59f0832103c26a406f82e60a8c03a406d81e2004c01880112256154c1db80791ab64d3c0ec9049095e1aac389806f01424e14045806d03660da411841d9802244ac01880c303b2356c045836906f608a42dc408ba2720cd40b99385036501e607883b7002600449448079108e0aec033825480f303c40089289091e0edc00980311b42022c1b486db0dba0dec85d82fd00f1022e6d0808b00e301c428d86070d7908a603682f307a608ac98840f1801a004c01880112256154c114823506d20dec384829f01e208ca11acd5b012a44e419a8235209206a438381b3270a2cd211ac09509660df2114c013012a00c4008859f1b42123c25990490e0e022c1b486db0dba0dec1e18079217242ea045c335034a1a82009c031255e00c400880130afe022a074cf6f076e154c12a9015047606b40768389045617cc1ba81fc8117004c018939706b60044018801325120bbc1db8537086e10d411482350112022c208841b004a09540749172846b3dbc6d082350a3e08ee1db855304aa40540d683890be607e2114c3b7251208a4044808b0836009412a80e907063b12114cda1027e0e0c28f8ec4802700c4008912b001a0afc824801303523afc078c4691a89004e15f9049001a00c49cb8011225608ec0099071240203c2009d049001a4e5c8958da1027e0a14009837b068e44ec05983c301e3095437690ba80274e5c1ba801303ba3dcc37886a521760054116870480270dd409f80b9272e08a42fb85f103d2165c349801300f203c2142cda1027e02e42a9848f209200349cb912b020a11ac3e3848d058e158c4108f3305aa0a141d484d90da615e46d781fd0bc24c8c14c832906462c8216acda1001a11ac3e3939706320dd416a81dd174a42ac35242d5891e368409f800d045217846fd8298858f142c1c342998a36158c41284d90ed215f2114c22903f108ee2cf823b007a0a6215fc031053f12cc1ed4299a5ce023a119c6ab0d5216841048eb30c0508c635586a91d5e16842f78209053e06aa112c6ab0d52121c2d083b70782180a009c0130471082637986fb05e905c61188f6e80630a0c018931b0062356c0b8801106ee0de414382830c0a41d4061911b03b206cc00182230b4e4e141a985ff1fda0afc3aa83bd094a106414c41d98cc607620b8c379006205c4234848f0506030c008911b03b20e4c6a241d980e214ba0b8c2830062154c037801122360a1c1bc81730cc605cc76f8f1500e21bf2018c0110aa60a1c14182ef0a6e00c430283b7090e106420784d309fd00c6018828700220bbc29b8283012a0edc243841108363d4c01f917280630a1c00882ef0a760a0c018848f096611940b882331ede0764383851b0a3e040c1bc840883b3) (q (ReplayFast.packedGroup 6 0x9408e8045074e33b426c4209963243fc54c41ff876e073a0f7c50b24e507b62a5853f22a22d9c590824f00c107ae8a88aec83d345445b340998c421894558406f8a3601bc1f1853f013206a42a481d583ce157a04cc09907c614fc2b18823100607547b787410c2e18bc1cc81eb03d21bec303807483d73dbc29f81d50e82185c2b1882310063ab436a81e98e5a3514047842d20c2112426792a883ab158c4118803104202641f1872d0a7e41247b7861703ae278c54c8d45015e4bfa04cc51b00de19042b188270f0e00441f181e903aa2e04513809915a507560f4806f0c82158c413876b0ffe1e1c1f181eb104e1dac008853f03aa16144e88625049907ae57d83f913c507a603786410ac6079e41081d7811e073a04cc08125a1023e3968d45086e03c41e083c30113045c044406f876e01bc257808f0a1602647b7874105121a7403c931b0851026625784b51ede405431783b3013203b62f786aa811f0edc29f854b0abe20840e7853f07c6023c24c80ed13c506ce25781fe811f01bc25781b30a1612d42dc80f1011e0e620d9c06f095e06ca037c53f00de075c24784970932277c01ac51b06ca00d20ebc06f0a920edc29f81d683c720840e7c8711e66154c8789323039e47a20ecc54903af15844108f330aa643c476c9323039f14dc19c406f87c6073c03741d58a7e181a0e7c499006101be28d8011076e154c1f1853f0ac6073c4f18b1715321894057806f0579073e29f80ed86c603b467341bf8c4a02bc134406f8cb201ba0d9c51f1e1d06c68a88aea835b150480c8b9683530f2c72e41a5893e0fda0d1c2791ba9060e28f856a82f314dc1c34177808e126a0b9c7350045018e2e4806282e30d342c1416f86d23fb20a8c3011749041e008800e81f3081428340798d8a1b2c03c40a38146083a076c1050b7103a600889c6817b152c43a8795104647a489893232346157c36a8659020a030c1c040b986b218a428040a186ce1c42047d0150cd21bec42f9288803300643fc4035a2b63c2c06180348113047423b407983aa075a038c9bf13b201c44f140778cae43fc314852b100901c62a4865680df208c8ab882680db2b4c3108ad480cf2e540158b968083284450a865b13b100f607c81408067060c02580470281007601e8032802707dc6a181fc8023004c13c836b06f6004413c820500da025a008c01304f20dac1bd80110c6e00749cb80b9019a033c3a8800d00dd0076009801104f20dac1bd82050ce2074404584330af202f419a4011802600441b582050ba2054413c837b272e0334067808f00dd0046009827906d60dec102801d019a033c008928502ee0f3c03c800c8023004c0618f7504f20dac1bd820500220cd41358041038235e405082a10f460d9c99e915b0a16140a00ec0131eea154c13c836b06f6081422583fb0cf2007407186131c7242544269042803b004c102827906d60dec1fd844b0cf20cd40e790af04ee007409f8e69202d00fe10284428027004c1438067063a038c824801126620694044808d0a82146c03a803f00e1019e28d80110026412499880a101d2152c25a82870abe208441188711e6a44c405b836722b601dc0618369272e47e4033837a81d322846bc40b793c244f44e940a194520ff44f8408d945246744fe40778a96157c03a88231d5a3cd437089e5227a27f203ad15113fd01c68ad91d71e1500fe1b080e8806b19649444013806a004c01f91d30d2201c421b91b6807f004c01a81a506d212d4033837b016e00fc1628070807f019c0d285531b1641d497b8393007e1422038c1a51b16057c07883ad05de121c04683cc80cf06942a98d8b21720bec284403fa5e20c1a01ac03f0026154c033807123a612d440e8f6f0e8203c408b83c100ea47b401a85d3089e173a03acf6f0c8e1d0440e84b506ea0cd410484ff0a12133c36e814080e3019c2a9803f002612d4050851f202a01d403886e9057501d625a8013007e0044050851f202a16e41ba82ff066a217c2008d7900ea4a6417689d50816278a03ac5b90a3e0edc2a9875902de089c1d186d102f2109a033c011002626e4033851f0c0a00344d891c7093a179c2598f1480cf068c01fc01306f2019c0b8807523a6174c0d9875d037e105c2dc803f0e3501d68e9855300260044202810680cf154c1bc8377002606b405b807500ce142c25a85b9202a01c4374803f1b9e07b402186c7037d01c60b981a90365019e1db855300e201dc423875d03c601940339289205e0f7494c850880ef3a5c77081b903623c7473a80770982078c032848680e306cc038822f028101d60d6855300261cbc7df87570eb201d4113936901da1d740df8417211216e40bcc03f09b503b611181790e0902de0088013137226b42cd851b01da02dc4de40ed8e5e03b20d6c0130c0a0254006817301d906a62e68e5682df155430292630a3e17fc28283a30b4604fc26d4107937226b44d989bd0a7e190a076d1c7002226e44dd89b30a36125c310856310463cd489e8fdb135e1afc6a2810307ea33ea074c36513a902de32d85688027004c141939710be16e405b40a1801a471c14f408993aa46744f1401381c602dc1db855305064e5c044837b069205bc25a851f09fe03c40508399076636040748411002645ca050c4b5076e154c28f84ff0802128409f83e48113) (ReplayFast.packedGroup 6 0x126443891e90daa44c432c8f332346030c9918105003e436c7a7819d039e0bbc1db843708ca457404a859f058204741bc84f080df0234410806f0a96123c01880a10c8101be00f836b01d61cb44108f330a963ef4413876b002214fc0378a2713fe27443129083137a09f41988197014a087437d82230226045418283530616082c1bf8025003a07f2111c197066209f41b58d6d27260d34136847b0d2108760cb9149061e04142c785d881d7208c79a882110e23ccc00886530452011c2299323234644c48f48497020a030c32c86d51e2e0bbc23290ba811b02f44128769003e0a04046848f093203ac3a0936f0d7e0c6428d81db8ce21c8c2f086aa81d7007c140836b10463cd441088711e66004411483452762098c10686a90d56168432a408d90423ccc2a58fbd1046200c008853f003e02340758f6f0c2e076c10e8ab3015e024e0498448843b3dbc317863926de1cb4140836b0a9620847998053069a07ee140836b0732078433586fb062e09bc082858e83b73dbc31781fa81d7023400f828110423ccc2a58fbd104e1e1c4118f35002214fc075820f272e0c7409e821d15a903ae008801f10420a041b593b1041a082c4388f33068a098c8d180c326de07540ed833301d5076e9b78281066a44840ed81dd023a368400292c7202d075686d819f033a075210ed1e51511083e5b386571565023600f828110423ccc2a58fbd104a1da4008808d1ede1d049b786bf0632083c28d89ff13a21c8c9cb831d137a44644f885eb02ba282c28f8e74841f3dbc317801f03f74dbc14088211e6621c40f7c34503c320741cc81d9833e066c19a408d803e0a041b588231e6a20844388f330022023411490db068a44c49d8819f033a1964105820d03ab12d408e85dd0282009402483ed22e640a4963800481db19ac07641a1834209ba0b2c2b5028105462be8744807f000c01f4149967e04f687f881b154d03ae84a81ce81c320847998fbd00c102f62a5853f01c902e619687ec8163081407586a30006014a051c6c309d5024e216869080830c7c30e40358d2203c4051401f803e00d44ec80410d2e0f8c582851b011e40640e787f102c9010600f8011006a2a3c4ec804116021a340498b0522aa208c79a802b07c62c0a049c01f006a2764020868d16020044547854902b22c0c037c08f03b1010600f803500824cc458240418a9219fc00f8011006a2a3c47d851b0abe208407081cf011e2c0a01ac0410a82007c01a806f00b601e4043c4a30a461a9a03ccd7907c62852037c0790a5a3ccc410806e80f328441c6887b100e01be80c864122a900d600f8041006a150403785290a4600449988ac1172e146c40e820306c63d9c7b78b2b0f2a1e5c799861706520d5439587b90f1e208410e82190552158c06c813c806b146c00f804100de007c0088041010e080c2a085230a5a032479990350912208436a86590ac6123c24f80350e82154c04780790b86410a043c541157e023c80c81cf0af62ad2037cd7907c620747b787410a3628544f3862f0d7e4674194839913ea1bec2a9808f2032073c8218a010f1a208442a81050276158c1f787228083007c03780410a363dfc5088a15010e1914509408781d201c6038802a808301bc00f851b06ca1d1c7858f7f008101c6436880705b501be998801f00e2146c7bf8549003e4cc4037851b03aa284a037c06f00e3084c50a406f80e201dc28d854900dd01de2a4851b0abe39344118f3505be44f435f808713cd01c62a480e90a3601be343855e80b72e4c1f18b94806b40645b7401f8a7e01bc00f848f092e126402d8211006a19044ef8071008d00d602d801f0932123c037853f006a278487f93311e6a02f44f1403580b6084400f8499091e01bc29f8035266208a40d4807190c621b4799880700e100d602d801f09321244247806f0a7e02e401a8a0880e3152c1b18149028e157c061810503dd016e00f8499092e1244247853f002226fc4e289cd266200d44e8401f80de007c02d8071012602bc03b8b150c4a2c5429f851b22aa459441182bd0186200c32c8449085a0bba03bc53f00ed024e038805b00de024c4f0407180b6007c008806f152a2a5c31091551046209c79a876b227a3f6c8418a8b0d7e28ac19984b502060fd46ed405b80de007c29f860700e20044229853f00b6024c5128a290a360af432c871922a227f2049c09321fd016e008853f139e27448aa882310063cd489e89c1096a486c02d83ae80e3004429f854905ee15844118f350c0e011e51290ff1399007e058801100de007c998851b07e2082200fc51b00de0044058874700e2152429f85611042208c79a801f10e239dc2938aed226247a432c86d5008e09d200fc8711cee2a5c546913d06d22a2c196801e80e301c44f040b18a3602c4998853f0c0e158c4118f35104200440378275045102c629f8607044d011e1b48553002212d428f80f1001a351421b820f02de17441a9829d008e0b6421b80f1096a42ec0f083c30445011e14e84b5002204540a882f3004a04740a08d33008e01241f6936b03f602c2113c50b0ac6208c79a882110e24cc4008806f0a7e08a475691310dc2023432c8226811b023487f89c2845328a487f89d0844f0da428585631042004425a851f01e200346a28437041e17441a9829d039e0f0c1e0822388ca))))) (q (q (q (ReplayFast.packedGroup 6 0x156c413876b210626f4412878f10461ee44108f3306aa0ca40f080a7265e006c88489e304fa01d408c863b0662038207cc0e3002614fc07c800f0a22151c29f855f10463cd440e822881f327c419489d10026003c28885470abe01d427d8823104a28a43dc878f03c23dbc0ca80a70c2e059c4de40e38a7e03e40d681d70026003c28880e3045d075e009822d001d06b607c81d7093214fc009800f0a8e14442af88270f0e49748b440f98026003c0eb853f0a8e14442af822501f206b4288811b045e0a0c0f1c10d1c2906b6396800f0a7e14442a3855f044a06b42a385110abe208479981e3045503e6111853f0a2203e40f642238a7e088c113822d0a2214fc11783330fda0392117d15114bd08b619680b9052e08ac0b6925e8457016c52342278a8e14442af8225904a1e3c0fd4223a09203e43a48b6709f62c8207cc5110a8e157c412878f03f608244108f33242a18ec06180f9163213ec571420994a613ec54441e383c618ea0fdc07f065607be086813a83af14fc009800f0a2201d40eb8a290e5a07ba0ebc53f09f6075a0f7c5470a22157c4108f3300b618ec4f181e381860ec20f0c14103b703cc08941d793e2144403a805b0172278a0d6c283272d06a678b8f1f0966106420d8403081a3c846948f091dfa305481f8c08834b14fc0c6c01302cb018c007414596ca1d245d041138a2244b203bc53f00ed03ae1aa832502ba059c10c80a706860592074ca9521fe2c52072c51100b61baa046c6e71c4901e602d8b1680ef016c104406386ce18aa02dc3630c55007e79a802a802701dc0728063003e016c03c84a30a960044031915510423ccc7de808d22aa208c79a88211e66209c2a5801101ca018c00f846d1582019c10a801314e901e6031801f00f2285428d915108da27d2046c18d16a60564074405b972a016c28d854122a211b45a7407781ca146c075808d00c603942a480110ac620844138f3310e2073c08980a103ae1ffc8d18fbd22620eac1e183c10ca601dc06186590f163c3c78b8437023a1a040a08f15034a13c47318b4081d702340088063157a25c42a4801f0482158c0f2882103ae2e4a074c3e316a1039600880e901ca007c31b848f035219c494483b7019e154c796806305024dbc35586a90bea03ac2bf865506820cd2075cac1142a0c749cb8b2b14ea0aec702868281d303ac008801f01d21d047b7936f0b5218bc0f740e981d6039400f863700c601dc0748541035903a680c86d880ef018c0748d7900ed03ae072848f003e0a041b580eb0e5a1d047b7936f0d7e16a418c8053069a07842ac814510aa076a0f0c01f01d60a049cb854901ca123c338851b0d2208942af847903c503ae072801f0c6e018c07585411af206b60d683c481d7152428d80eb0abd05369b7828106d620844118f330f723ef45a9831d272e014c5958a75040205320eac15d0b5d06367de8aa881cb004400f86370502018c0728ac10a36152c2b1882110463ccc79a8fbd16a60c749cb8b2b14ea44f40ae818d172d039600f936f0022018c07281d50e823dbc317863903c207be1a08335006602620f0c01f00c6004407281d5003e3dbc31c936f06d60a043968053069a051412c41d58a821524140836b22aa20841b393b1233a3ccc438874d041608345a883450cb20752072c549003e4dbc140856110423ccc43880e51ede18bc0f7414d86aa057410c41458c5e3ccc2a481fb003d03962a4856110423ccc008867f00c6007c12080e501d72084008801f0ce221c4799828106d64ec41a2820b041a0752072cfbd16a224c40f28aa880ef01dc50940e181864e4a06fc33305e102f613f866b23990266140836b022e078433585f103f209bc136806580ca40ac1058093823a0502031c54b0a7e024c24c8561104e1dac3c388231006018c2aa801f228602f406f801f0022018c04980bd08da0f8c2a5853f093215844108f331f7a209c3b588231e6a026455890832462093c39b8a2d066e2a6c35f8333028e041425a81030b72376a05ec555228614fc2a584990ac211b4070409380c6007c05e84970a96155429f91430126039205ec0630a9614fc2b088211e663ef405e865707c63efc4fe40bd80223efc4e140939f7e0382046d0190c81018e03180bc80df0cc4178406380de12644108f330a963ef4413876b0f0e208c401808d002214fc075806301c2037c5594063803e004407588230a9620847998fbd00c61264413876b0f0e200c29f80930026051406fc0af0c4a112406f868b085a030c32c82ee828b28d428d81508027154c396836b04fa0cc40cb821d014a1bec0a68145002613d485f865106fe16b40fb40138df6065c732826f27260c2484c811509e613f42d584210025051610e81970446030c23a814504da04149c74223832e154c137939308ce3ec20a8c8250ed2209c3b590830bd20cac30b815081270dac24c854b104e1e1c411880310423ccc29f8ad3015e4794543827d0662065c10e80a50df6053430b8092829b1d1433a814d008a0dfc9c64063893200441208653041e146c0368f171e3e12cc206841907920edc20d8efd1e423c246948591182a16ec031807f0fee3a7441e81970bda2a248ee8a3480db01b432b8625175503ae41081d71042044c24c8f330a963ef4008865301d63c5c04c80e0822707fc25940eb9042) (ReplayFast.packedGroup 6 0x4032019d10d0065026636f8f8b2605021e9bc852c80f3154405040738a5a4adc2c940398e5e1c6437c856680633dbc31c845f00f1001e04380670026008c01880070072011e0868511017100e6086851116a2150402d82db04422b9441180c31e6a4cc40c98b5100c200ac554401b80e6004c00785110062019c003800f0e5e1d0408d810d1ede387c29084cf09960f240a08dc71c3643e401c83951c021fbc12b801b1c320ab46a6831f1635006e7b790f90b520cd40d782950422006c0bf86610c1e011c32840738026003c01880070a2201cc0888098817303a4292915080e72c6c39f8b28807715b40704031807601b4072800700ce00ec196803101f201cc4108f3323c20d8c66680b905e205c205ccb03160201c4547407380e602e435f80f681f3144488e85630a82118c6bc40f79042208c7998f3523c20cdc1b186970e762c0a072c4f700cd00ee01d80878c8a019a01dc067000e004c05b8023007615045c9810d0a4a14442a38d79010e128c34b85631f522084071c6d51e7d00ee88e88250f1e208c79a88211e661444397810d0c56016c31d8337018600ec5818a1300ee01bc539403b8e7a13ec01d83b115b1038633383d8816f4cc4033c013000e038c5c5806716a6043c2888b5300262e2c38a852501d1019e009800701c602dc033806d171604341b485110a8e2e5459580e50a4a2854251856310420544799880f14ea4854273833101c22c12072cb8b021a0da4288911d00b62094582878f142a199453a83311ec9019e009800701c62e2c05b8b970a8244744118f3500ce2b042a0911d10463cd44108f330a2204348f0805b04420cdc58280c30e7a09e430b825d076102de00380e3016e15045cb801317161444292810d01d203945a940e986be1b9c7da40e580da2cac19490491ede06545608a7523da16f2071c01310de003a05bc0b71ede18e430b818d000e412456080131716447428885470e5a28547bf814d160902de003818d172e001c05b8b2b0026001c5c5911d10463cd428887150c560a5c196833724ae1cea05bc013000e13ec5c5409989f62d4203cc3d90cce0e6203ac671078d011e7b7862f01321d02018c0130045001e02380310c8a038c0098023000e00c429f85110932151c2ae88231e6a1ee44108f33242a18ac19f83371eea03a43369231152d001e018864500623dd40038031266214fc08385110932151c2ae88250f1e208c79a88211e664854315810d066e01d40f5832d199a01dc522816d0206063a03bc07f268901d629f92310e7606c435f8072800f00c41b6872f0026001c102827906e619ec32f8fa8800f4cc429f81070a2212642a3855d104a1e3c413876b10463cd44108f33242a18ac086863b24120314063833700ea2c545768ae1121a0ca433281131d0a291407980f501ee0a0c1988141000e178c7508ea303be1f9c8378e9e80eb48c489e8ade80db0a5c081921b1b660cbc2ba404780ea01dc036881d00624cc429f85110a8e157c413876b10463cd4315833708a6011c03c873d092e02dc19682f1210626ea03bc07700ea00c4009853f02d614442a3855f10423ccc02d8d950fda0ccc0d140e3a66200c203ac0311eea01d205bc5110a8e14fc3159151066e48c44fe407780ee02e405b407386e21cbc14b8353040e49fc19680ff037a0f5402880731f2d02de018807700da02dc36681d2816f00c4196859500f3151c29f862b00b60cdc4f0923113bd01de018853f002601d439783b102d6030c2a385110abe2084799863a80eb00c429f801302d614442a3855f10463cd4322805b016d01b6009816a8063069403b80750a7e004c00785110a8e00c424c855d104a1e3c07181fb00da01e407281450a7e14442a384990aba208c3dc862b22a20cfc19b866d156503961998e0681c309f436a821c80f314fc28885470932157441187b9150e03e451a406d8a22151c24c865300da06a203bc0750026003c01880e3103a144424c853f0a8e1574412878f03f6208c79a88211e6601dc8a8863b041e030c1328a890a4e28d203ac013001e00c4071807501c214fc28884990a8e157411288211e66039408c80790236144490a81e304fa1baa08cc53f0a22151c24c855d10461ee45538b3d01f306fc31540798a7e144424c85470aba089407288250f1e0ca403c83310a7e14442a384990aba20943c788230f72208479992150c560434089833f066e04ec079866d00f6050454c817704fa453a03cc3310a2201e4086811304fa065c09d80f300f605040bb81f481cb14fc28885470932157441187b9150e28d45298625015e0d54797862a81c3004c00780e3006201d429f867f0e823dbc35f86170c5e18e401980e1032a039404cc09926dd038628884990a7e151c2ae88250f1e07ec3b48823100628d452980af0652043408984470e3e1c8c74286e321c101d629f85110a8e12642ae88250f1e208c79a81fb0292082419480e1066201d4329806d1dcd01d629f85110a8e12642ae88250f1e07ec104828900e903862a3853f0e92083a03ac53f0a22151c24c855d10463cd409e88211e6601dc0f4863b032e4e7a018c0e313a2004c00785110a8e14fc07c8031144e156c2938625104e28a43b59083137a03844f883330026003c2888e0700e9038607c8a2701c6274431280310026003c2a385110a7e)) (q (ReplayFast.packedGroup 6 0xee43cd887b22520ee47998821004a004402a82db167d01561dc8f3310420e943cb88130f1e1e643e180c906c6152c008851100b60434292854109ca199456a804704060692015c007002207b427d886f145100660bf8018800f001c31f8019804a001c0158055003201f4483886f020e2c2454a8071162a072424f818315ed01f6009802b09460e2c00cc055000e004400c800d1619006602a801100562c5c25189150036152c05085250a2204342b18821104e2094799880f0ffe1e3c3b483290c76139c27280e103ce04e406380c50dc63fc403e80f5003102860038055002200ac58b80110946152c2b088211e664824577850f104a1da43c788270ffe006c08683290cca03845238afb066212ac76f4055800e01540c68055000e01c639680a080ab00ac1dc879b10f64c0c01583b91e6620843ca87b9000e004402a8b3d029a2e04277920b02aa2b4c30b80a706aa442202ac1630057001c0158055002221bc4f1402b800e00ac02ac00d02d500ae437802a80a309140a4402b800e152c00889f1144e014451481eb020e274401580d101bd01460088a2700a24d5c0b540518e5a0d8c00885110d1218ac3ca8f330f3614a4410887b23a6158c0df849d03c21cac5058369051a482c0aa83530c6a1dda008cf750c8a004400d8051266201542a0821300aa27b40f6807102ed015659d816313dd004602a933103b6004427d802283b700440118511000e07cc0f884a30ac620943c7832903b648120f8c1f1162907ce008802313c207c61b19205065203cc19d40558e5e015400384fb0143471c0074055800e4cc405080550946001c28d832922aa208441388251e661ffc3c7876902c62a5c10a842b148a2bb41988edf09562be407e80e18102052c2f3839101c10156998800701420db439789cf13c20d542a583630a3610bc0f891550abe123c02a8529244a055430b8661014e0d4c146912283e3001c21788211e6647840f7cd45001d02865688b15144a152c7b380a10a363ccc32c8821029a158c2ab842f16fe123c92c41ed93de07ae2a0805a83d32084799920900c1079e28881ee8003100400041e38a2207cc0f141e5a02635bc0a041e38a8e127c286855c83c304444ff40a1877203241b180a083bf09ec7ab41d784e60c320e9c42b164102e62a580b8807715dc01d41cd80362b72028c2a500a107262a881e480a70dbc02941c78a3e1c720e1c55305b106fe89489d0837b17ac1938e70837317a40dc41bb82ba0c9c72441b982ba39ea0dbcf3326460eac27181cf004506c6193887c82470c9c00b40e38b521b4a06fc0e31415025e14d81c12569009601282a500a2001c3f6827901be025a07ec00d001d0156251849d14110096003921b016a499c08182a500a2037c01283791afe0f4414b80fd001a046c0e08055012a048a02ac39d09560eec8178055090d009628d831d054a014406f921b016a499c081800d023636f401281c10362148404a82e283630e7425583bb226e40bc02ac05509b1063e2008553085e18ca016c02d1d71025e10280968247063c09141ad8da2091a0d0c66b0341054e2f985f90089015636886c905350146009801b0a2213741b1810d00b614947da86d502a60da414b832d00aa01440f8814f063a0b2c0018d89039a47f20a9c51106c6478479988210ac6123c086805b0a4a3ed436a8541000e137408d81ad0c7e054c023843882a70db470f87530eae1484333853309da3f040a986610c2506b6288836323c23ccc410856300b6150440e804716c6128c4fe41a99c2a0de470c41a5a12e092202ac0f306c6151c26e805b021a149402a8fb506321b543b88f3b1f2d004e009800e8327054c8e7402b8406171c0154013801a004a071c0a702a902de31f80b68037038c0d2801b15b621bc0c9401b81c6006c0d2863f15c20b6c4108f330a3615048a88ad71f7e2b8c1b3828b24fa468a0d2c0e315be069456d81a915c2150416d80710c56208c54583371e6a1cf430b80e3003621bc571872f0aae10bc90280bf098d06a6071886f0c8a2b8a0d2c0e315be13740d28ae100e2041c54541a581c60f8c5718adf13a6128c0f3915481c7001c07188a103520b6c4118f35104206941b48297065a239c998854103922a620d2c1a90a3615048a8863f2662069457741a98c7e4cc458c81a590de06320d1c33305124be2071c007103a481c2a5851b01c606948ce81a306d20a5c19688e710420b6c2b189e109462c520d2c9e315322c5c0ac8b1881c71cbc2a5851b2436040c053800d0046043402381a3052e0cb40b782cf01ce1ef410086bf0d92056c0d285250a82278458a84a322aa208407182ae834b152c2af862b10460cdc3dc8f350e76085c54b41a395da2a340388aea83274cc4571418f889a04b40938dc68247337c687812319a506360068022831714ec218400da38e00340c1c4ab030616e20bfc8a1000d05de08389c0829b14641c74149a4de239a0a2c6c30e3e215442b880f1e6a130a09ed1191c0a1a92072d01301c902160428ce482331704089c18b049616dc0e3410fa472086207fc0ff021e06e40e18cf2821f3a640db8d2481ff3b8c68681bb1d1d00863bc80211b8604a466740f99d1244fc76840f783761c82074ca51051e296a04cc515013103962cc911908c1038628985b48173154443b40a1a22e) (q (ReplayFast.packedGroup 6 0x784186405b83a6058c02d81eb81060784270405b8356074c0b1831b02160d5c147835f0d86016c07982b91eb612043e4405b82c61b0c1ab87350222008c02d821b0daa0b8418687d10a46426a02dc73502c6044401184b5075e0d5c32c842f038e064c02d806883d3451c17041e7813201dc43080968033020c0b181c9017e1b0c00c40e9835602fc3108192800f001c07441e3800e104a0f0c00708a9077e0038406813f001c04f41db800e227a0e9c00713f1072600389dc837f001c54941b9800e2c420d5c007143d069600389688327001c507418f800e2ba20c6c007163d06060038b4c82ff001c5a24177800e2d7a0b9c00716c105a60038b7282cf001c5504165800e2c920b1c00713d505660038b3682ab001c59c4153800e272a0a8c007155905360038acc8273001c55d4137800e2942083c007148103f60038a3281eb001c52d40eb800e2a02070c0071505037e0038a6e81a7001c4db40d1800e2992062c007095102fe0038a20816f001c57f40b3800e2c1a052c007161d02860038b7a8133001c5c84097800e2ea2041c007144501f60038b1280ef001c5674071800e2df2037c00716d501a60038a0480cf001c5914063800e2bd2030c007156d011639887330089016e2498f3680ab33dc75080d91aa5011e06b8d9c802f001c3e587b913d6272c00b89b6804f05a40598236804b0d5c361854324ee14b200dc0070035007e0038082803741240414013800e009a008ce81000f001c0088067003e006c023801b003e004c012801100ce02dc304886f1661006e28d80070022019c00f801b00260094008801f000e02dc59f854122a22c842a5855f104a1e3c037806709ba043403b806114a5011e2a08062803f0154023801f00aa150400980250022019c0038b3d0a96128c16b8561154e2084799809703a5007e02a8541002600940088067003e27c202ac055002201a4033405580de004c012801100ce001c59e8b3f09460154019851b22aa05444108a531e66016c0e9406f80260094008806713e201a643780fc80b72084799854b0022019c003807d00b5018e031801a80c319c4256842f05020b9c1b58331032e454c300826d019a0d3408e8d6d0282053c18a8d9f014246e200dc00f0ce2006a023c5410022019c00fc00d02c9004e0088067001a003c43780110026007c03380470c1205ca023c4fb0025007e009801100ce007c030804706ae15042a3911d10463cd439d873d0c2e01a40ac81e880d3001c008806700d201ba030c01f00261504008806713fe1d24023401f80260044033801f008e0d5c2a080250022019c00385470a22447404b8823104a3cd43c7873b0e7a185c0378159021a482c0308b8080df4474412878f0a220044033810d24162ae4030c08103c60ac409b401f8022019c51380470a8200940088067000e447404b8823003e2742023c00d02e5004e0088067000e01c400980b700c2123c24f8b83085e19c4962800f00de011c5b3406f8022019c05b8061085e127c5c1848f000e19c401282e70742367c56a8281078e00540aa83150142421c1cd8a8880c302dc00880990022019c28d856310422094799878f00c218240074061816e0044003851b021a18ec03b80c304ca2a22009c0710022019c0038013091e128c24f8bab085e2e0439683a1031e003c02380610a360044003806723a62b4c0128033085e04341888fc1244a14c4053861701422a1c03b81670f761e42009c01300dd02665b3828f06360044033842b0f2a3ccc3e58821029a158c5c18511073a041c007917315aa45040798355094d01be008806701fa1374086811b065206a2009c01100262eac8aa8827004a00440338007012e2b5410a806f1511004e00985110ac620943c78011000e0264086866500de2a1a04cc5110ac620943b4878f104e1ffc41187b910423ccc2a384dd004a001c008806700aa00cc086863b028e199419f8337014a016c19480e103ce29ac0698098814b14442b188250f1e043433284dd004a001c008806700aa00cc02d8a3480e301c400880b7145101c60088067145201c4396842f03c207ba038c071091e004403380071452289c396849d085e282c1d080a5031e05aa052c011000e00940338055006627442178a27062205549128531014e185c05089bd0372059c22285cb0f6e3604799825e814309f4198819703ea07dc20f84de80e301c400889ff056e10aa038c0a1004a00445148a27020e05ac4e880330a96004403380070a3645544108823104a3ccc3dc87cb0ed201f44de807101d502860088a29144e009400384dd0022019c04b89d1021a14442b188211e66478441287690f1e208c3dc8329027203cc18881410a62029c0508a0b0a42179c2be84d681430cdc19f8099a54e482a04bc36f040a174490280bf04f208dc3518003009606043b2809680fb18fc1b5827d0662065c0fa81f7043a02941bf86fb1eaa0c240a98417083a09b4305856480e31754327405b904e1dac4108f33000e0dac2a5801104fa0cc40cb81f7043a178487d845a80ab02fc3258414807f0f5c338827b040a0dbc2e881df033e00fc0d582388037154c93d80cf003500ae194846e8037120c256842f0d323cc41e0853d07e612ec0c9401986520262003c0070032004c437801b002213ec58c40198026006401280070056) (ReplayFast.packedGroup 6 0x39ac05380c5002e202c3d887c102310196028815300e201a4055805b0e82065435f801d00c9014601a807100d202ac0b19049017e006400780511036150c033c609032501460b180690156412405f83570e4a00d4041807103920d8c02d836910c63ccc438913100ce034c19880512345019e03881c910c621c401a808300d202ac8248019001e058c05f83570aa20d8c00681b3032601642a1851d00cd01c602d806901560a041b4803526de020c437800f00fa01c40a9407d81621e8c89086da80e3058c02d806901560654069828104220574037c1e51c8500d601a80698cfe027a031c059012a0212030c33b001d0166034801f00c20a2402c939702fd016602c806900de018c06483630c7e02840f1919d022202f403881690a460db40eb406f83c601bc0bf919d022201c431b816880df0654030c06100d2034404a807f06f2340a030c0d100d2025403f805900d2078c068832700262ee445091c71ae2018429091c303750166043806306d6002c03781e30166150c02c8061040a3dd42e2807080b301a4009873500b244044318f3310e201f47ba8070816701a4043800b016e02ac03780a1008241249cb8061015e02ca043c0b7015601bc03481e30192021c144828701a201840ae80af06aa080c078821700821edc1b48f3325ea468c038408780d202dc055806f010e018405780f1014201049cb80b281e301cc9988070810f01a406481e306c641240508543017a05fc078810d02d23efc043807081e34de40a140bd83c6042c0888fe3028605a403887970aaa0db43e981e8816f01a433f801e8167078c152806904220344887815d064e11c471a932f210e01fc30c407d8aa201a47b38063015e078c152807d00b23ce4434886b068a05fc3e687bb032e048c068407d8142078c314845080bb067c330805c806b4cc4055402b806a4cc403e81c9003e46740c7819500fa072443780b3003e15441b386c3020e00ac05b886310d23ccc3b48147024a07fc0d88062805701f40e4886f0166007c05b886f0166218c434878f005607fc03140b79036150c30480b6811307241b687570daa074c06993730642061c748837901f10196108816301a60c9c27c9342808302ac019c0f1103a00cc04485510e8e18fc05e90491ede185c0208181031e06340a8852d040602bc1aa83fe80830104144832300c902f60e981ed02c501962a88fbd0f3621ec3cb878f02160d9c0b086e102960422020c5511f7a1e5c3e9810b02c21b8402081cc8067207482480331ede18bc9b7828106d618fc19a83990cd602f40cd85f104da019430641098e9e078c32c857e81134cc40b980830026023c044815481e303c4998809681ff46740aa40f1a33a05da063c35f0fae080408440ab803e06aa052c329065604da033c6c3037a1cea014c5f10051016603386c3014101060208136807b0ca42a686df0a2a051201dc55106ce366c0a3400b80b20a0400f803b00b2002c19580d28017002c140809e8017040c01e800b06f20b4c07380d3050206ac3a381e10bd23bb42ef8ee4807b3dd4041400b86f20a0400f8279001639cc88c8281007a054c0d586230e8a02fa01ec00b02c609e47398d6f22323b9c6f482b11e4d002e1408279001600f400981ab01a6054c05f862306563b9a01ecf6f001709e48938009001646bc01e406b99de4464702877b01fd016602c80a5050e00ec0e48379037e041c00990d70399016633f8034807709f41448035803e0722001c34f00060b2a00ecf6f0c5e00740a08777006900767b7837901e61d0435f86170c7e0c6419a8031003a034c09b80e1020e037c07e852d015e0f9a01ac33500620de41ba8f6f0c2e18fc3968353051a0074069813701c2041c06f80fd06ce1c9c05780aa803b3dbc317863f0c2e1d04019872d07320cd401d8369006a00746ad9261269e488c0a082f9070a017426884cf09920bcc9778e310386470a01ac72d02c6054c0e4808306ce05741aa82030e4e086488f87b7051a3ccc1a991e1006a003a00ec03300fe007402c81bf0566073202cc0c9198d007631f809500b200742f780c90369007600e8013023e00cc15d934f00d6007c7b787410c5e045c0d08107037e073412980b680d7007c00d8f6f0e8218fc14484bf0d3e047c15d8095028201ac26884cf0841023e0d7801302aa0c94047801d269e016400d803300ee057405c80c900fa031c9b7801e818f0de4959801e8173361c1bc8d84811f01fc0aa83250036023a02cc01d00b1023e0aa803300ee0574316408983e2153c39681ef086e02e407885510636042c1af828f00b60384047818505ca1f543cd8143019201f40cc819b0111023e0f8855101c21cb405c91c70a9e07bc078808f096a151418d810b06be0a3c02d80c700e2147c80a85b903d61b5499382e901f61f5423b91730f361b1408b84110286213498740c781c2026421b831b02160d7c147814b092a1e3479987cf02860b8417280c30192031c36a86e5032201f428487ad04fa0fec13790230fee01dc0608467076a02bc6af41f18636042c02d8fbd061a1e5c36a878f03e23a1400886e1096a173c03841f19f7a1e5c3c7830d0022142c36a831b021605840a582dd00e107ae00f801b0bf60a2401981f880b7074c0b1805b017e04440b0800f07c6020a02dc05b2662074c0f5816283db)))) (q (q (ReplayFast.packedGroup 6 0x3b402e86fb0092016c18b871b020a142c01d401580ce1cd401281950062023c07040098036004c0338735004a0654038836906f600740048f6f0e8216a43968735004a0da41bd806700a6082c1a6862f0c7e1b14049839902ae030402e86ab029e018418b4009802a002403a40258066019a005c00b000e39ba002c003095a00bc0018005004a00ac2578095002e016c014801d014a33da014c003095a12bc02d8005004a00ac00b9331091e00a408381cd03aa06fa015c005002e412401a800301924cc42578025012a123c01580e1009e153c143800300b62edc663846903dd00ae0128003095a005c24785510a5a013c3ca80df026e01b407540258006009400093968053020c0f34025a662005c0398003266212b4257805b002e0014014867f0082123c1ab872506520094064810b051e090c4c6402582e600940c04029800219fc0e6939700560102002c671095e0a041b58029007e00dc04a8069033e0674043827122de0d4400286030b4a168c1f6920d0f8d00160438029007e00dc2578095002e01a40ce819f06d619c41408271041a0d448b784af095a00141cc8093241a38bc07182670f8e0fb2043c281005200fc01b84af012a000c034805b176e09849b7406b821a008a034c2810ce2000c00b84af00b612b4998848f04de030c09e926901c203f406f80af01b900de140939680530dac1408671095a12bc33f80410e6a01ac300803726de00a434d808700d248341a88f8c80530a0433880050cea0774014826f0e6212dc6fe4069a66212b400b867f008201ac03984af0ce20a0430080370e6a1a6c034808786d60744136860d1b7638bc2d6830880d319fc0208617000612b49b784af0ce20a040358601006e0dac39a9331002e016c0ec808b1c5e1bfc0718735002e345c69584511a5a01a40db886280d701ac9b74085827e375a01bd085006d01de03b80e102ba0552041c55100b61b02040d01505fe0f7a039c0ff031901c6003801e80db3cd4394406b802e0cd2034c1550d86025a01ac0350399018e3e2800280c3173435990fb02ea1c0a003c003000301c4005828700c2050405380010192001c03f815d01b61e0479991a3266201da003c00b05120a1c038800100d20d5c017806106ee050405a8379050203f4101800726620382003c0c9054a14b406a8799000e0a9c15487c3067a46f46bb400185120a1c005807100d20d5c017806106ee05040538379054a0794140800101fa080c06482170f6e3ccc97a91a301c1000603f832519ca018c98d84b1000101860798071054a00bc144800b00d602941b1818300c101ae03882a50512025402d80730d3a1a7c05283791a16341c035806d1a1213346824073805e04fc8e74071802e01a40058287051204dc0b3820306b2032499881550a5a1e643e1835d06f20ddc0be818c80d30a1c017863f05120534075800b00fe032400b81e502b20c940ae835500d2029c0a08379017204049a78ce480d3036c3b69350805f0a2400b80a5005d010e04180fc805f005c143828900d2056c140807100160de4021802f24c24c6c9988cc300fe03f409b80e104060d54296807301aa1e5407582ab05523dbc30b90d8805f03241b180171a6a2fb409f811f1aee3324090807f028603f409b802f0f29010e00580c9050e0a0414480af01fa01fc99880770aa21b0402c843d263a36ac6648417008611643c1406985120a04143807100160de400b80c9010203f40b3807f26620c9403b85510a5a1b043cc87870f6a036c0e581c5087e17840c280690f064c6c660408180160a24143801706f203240388281015e0204809817b0ef635bc6ad8cbf1a5e04b469a408180e202bc0058289050e005c1bc80c905020294040408381c201cc07540819b0e49846a0407180160a1c144813901be0694101807f266202643938365019214b400b87950f3205943dc872b0f0e1ed43e1832502ba0d5410c82910526036c08981cb038a40342c680ad01520624038407d81c2467407a40718cba16fa02cc49500b101b61f0805880d70fac02c4069835e01aa033c01f00050196102836b06a5016e0408058808f3a840238cf680a304ac0998e50806b00ac0dc40178026000e0288083002e00d41968065000605c402d81a70391016e00b921b013a00d414b832d26ba05c4081805b001e0904006866123b60302001c017006a0cb40b78103000501961b3832d06d202ac18e800b0cb644cc6658879020a1f0c1688185049608040b7825b196d016e437808300a3005c01a8ccd04020cb414b921b020601b48038171014e039c05f86bf034605b40ad805102a60d6410f4051815602fc00b862301d2481c0a9403580a200d402d86f52256155400b84b50c22019416183330359019601a805b2256155433d808880b7014436a81d306be005c0b581df0236153c19185151c320ccc06981470f2e1e3c3e98769027603dc1754051806a0db40e987570aaa05ac0ef811b011900d6041919d03a500662a686df0a2a3e2200bc16300b60da403480ab00e207241b1803501060144393815306aa080c03280bf0d86005c19881490032218c007910100cd005e02d8071039200d4041805102a6058c03280bf0d86080c1aa872706c601a4055836903b6034c193815d0fb20b24087828d0526064c30b86270c36062c25690c301ca) (ReplayFast.packedGroup 5 0x4121803506d6031a00bc0670cfe01040098073000206040b985431036218c799852d0bb6063a00ac0670cfe0104008818102e6150c02f881a8023019c33f804105c20c343e885231f89002e26e81df023600443808e24800f01c40058007002a001400e4007800e006c03d8141000a00ca00ac13f000e006c0a7811b002a005c005805b0012026c42d8d39053a12e42c080ef018234dc9788065007e08e429a90ac8037002c02d802d00ce04fc257801a802b002c00380150236007c09f8020803f001c00a811b0016016c015801b804a479a00ac00b00f60cc400d802f001601ec00a805080370cc400d80150662002c03d802e802b002c003801519c2050200dc1a9000e0024035400b800e0024011810d003e0da400d800700fe0024011807b0062009c00b813701d6002c01e8067000a038439792f90066420417981411f4219bc69e4027804e007a018c07100b606a40968dc30062133c20c8e110e2e383a013c19500cd007e00380130236077c01481a88037009c003801700b6006c19881df0236007c0158067050601ec2fd81f91c16036435690f91a75007e00383310236077c141805b03ba007c2578e0b01ae1aac0658d7c8037009c00d802b00b500a619483230319006e141807b0036049c090808500a9006e14180070036046c018812d0351006e141800700f600a409680310066006c128885a806703ec09f8d390f8900c67058dc301b204fc69d40298506001c03d804704a2216c7044027800e002403f80eb002e04dc011810d007a03849988066800f001c28f805a800f016c003802900f601c40098033006e0edc01c89991ab600c422b802d022a009a01cc03f003d00de02d8007005200dc06780cd023a17740e081410176438c8b940378066016c03f80290012041c0c180390086037a019c01300e2016c014807b066200cc01b803b032e024201dc1f503fa012c8a24037866201c403d8130806700a4003805b00e2004c00481c700630da409f84b50b72405497883050df61a8c0228352800f016c0338007095e0072017c13f0261005603d8014805301c402d80290056007200ad2e502660052014c05b00260024014802d26aa12f4026402d80e20082015c4af00cd00a602d856f0b71009606c8d57025234ea010c07b0041007603d8063005a04fc097801b9aea035c6ec401580f64b72002c00500cd002603380051ede006c03887410b521cb439a802506d20dec0338013032a0074029834d0c5e002400a8115224210ea00ac009002a006c00980670e6a00940ca8f6f00e20da41bd801d0e8216a4396805304160d34052863f0c5e047404983990182)) (q (ReplayFast.packedGroup 3 0x14007801102a205cc00688631e6621c403c8589039e468c898818107860f040618659015e0164051842d0f150036033800f02a219fc02090ff001a0602008c0670cfe010439a93310016008c2a9801300e60d5c0148007051e0044085801b0daa1e3409a813b01e6142c25a901509aa135c0bc80570989003e007806700024e5c033800f0012004c01f8035000e00040648d03263636a200acd03012a147c25a8080801f019c9988067002601cc450801500ce19fc020801300e6228400b828f0daa002c0078357000e00a4085801b0f1a04d409d80f30a16057c25a84d709aa4054869401b82161cd4392801300ce) (q (ReplayFast.packedGroup 2 0x1c07581370d8601f400c8000800f003c00980672662001400580770012001c0b3816110de00040a84007801e004c0339331000a002c03b800902ba01cc437800180460da4003800500ce000400a837a80170014009800f00ce0004037400580ce00049cb80670cfe010439a93310016008c2a9801300e6) (ReplayFast.packedGroup 0 0x180050026029400480672662003c005807706ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34357 : (runProg 6 (evenMask 217) (s34357,get4 s34357 0) p34357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h60 h64 h72 h76 h79 h80 h103 h106 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s34357 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,(R Z4859 u72 72),Z1042,Z1042⟩,⟨Z1848,Z6204,Z1848,Z1848⟩,⟨Z2677,(R (R Z7319 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u12 Z159 12),(R Z3988 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u96 Z1236 96),(R Z5410 u112 112),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2023 103),Z6584,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R Z7568 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4400,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1400,Z5555,Z1400,Z1400⟩,⟨Z2237,(R Z6823 u24 24),Z2237,Z2237⟩,⟨(R Z3048 u124 124),Z7770,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z933,Z4680,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5785,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),(R (R Z4896 u72 72) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1865,Z6288,Z1865,Z1865⟩,⟨Z2748,(R (R Z7391 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4030 u72 72) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5438 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2049,(R (R Z6652 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2885,(R Z7635 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z567 12),Z4448,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 Z1422 60),Z5597,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6863,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7836 u64 64) u128 128),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z981,Z4716,Z981,Z981⟩,⟨Z1751,Z5859,Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z7110 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R Z5335 u112 112),Z1148,Z1148⟩,⟨Z1943,(R Z6456 u24 24),Z1943,Z1943⟩,⟨Z2775,(R Z7510 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R Z296 u72 72),Z4276,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1343,Z5480,Z1343,Z1343⟩,⟨(R u106 Z2165 106),(R Z6719 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z2947 60),(R Z7667 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4499,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u29 Z1476 29),Z5663,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z6948,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨Z1005,(R Z4800 u72 72),Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z6004,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),Z7174,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,Z5373,Z1186,Z1186⟩,⟨(R Z1975 u110 110),Z6520,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2812 u39 39),Z7532,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4320,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨Z2198,Z6793,Z2198,Z2198⟩,⟨(R u60 Z3006 60),(R (R Z7717 u64 64) u128 128),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z898,Z4587,Z898,Z898⟩,⟨(R u29 Z1566 29),(R Z5701 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7011,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3325⟩,⟨⟨Z1026,(R Z4824 u72 72),Z1026,Z1026⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,⟨Z2628,(R (R Z7247 u64 64) u128 128),Z2628,Z2628⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4866 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z6224,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z7332 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z177,(R Z3996 u72 72),Z177,Z177⟩,⟨(R u96 Z1245 96),Z5417,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u103 Z2027 103),(R (R Z6600 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2863 u24 24),(R (R (R Z7577 u24 24) u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4406,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1404,Z5573,Z1404,Z1404⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,⟨(R u60 Z3054 60),(R (R Z7790 u64 64) u128 128),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z942,Z4691,Z942,Z942⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5805,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z7085,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z4903 u72 72),Z1127,Z1127⟩,⟨Z1869,(R Z6404 u24 24),Z1869,Z1869⟩,⟨Z2754,Z7490,Z2754,Z2754⟩⟩,⟨⟨Z250,(R Z4042 u72 72),Z250,Z250⟩,⟨Z1315,Z5445,Z1315,Z1315⟩,⟨(R Z2054 u39 39),Z6668,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2890 u128 128),(R Z7641 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4456,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5623,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2300 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7848 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z985,Z4731,Z985,Z985⟩,⟨Z1761,(R Z5868 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),Z5340,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,(R Z6472 u24 24),Z1948,Z1948⟩,⟨Z2779,Z7515,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z308 15),Z4292,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1353,Z5498,Z1353,Z1353⟩,⟨(R u106 Z2172 106),Z6737,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2982 106),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4512,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1490 93),Z5670,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6953,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z1014 u24 24),(R Z4807 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z7202,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5380,Z1193,Z1193⟩,⟨(R u103 Z2007 103),Z6536,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2819 103),(R (R Z7538 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4352 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R Z5527 u112 112),Z1383,Z1383⟩,⟨Z2217,(R (R Z6805 u64 64) u128 128),Z2217,Z2217⟩,⟨Z3011,(R (R Z7729 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z907,(R Z4601 u112 112),Z907,Z907⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5755,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2491 49),Z7019,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3333⟩,⟨⟨Z1030,(R Z4832 u72 72),Z1030,Z1030⟩,⟨Z1834,(R (R Z6100 u64 64) u128 128),Z1834,Z1834⟩,⟨(R u60 Z2646 60),(R (R Z7286 u64 64) u128 128),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z4872 u72 72),Z1095,Z1095⟩,⟨Z1857,(R Z6247 u24 24),Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R Z7340 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4003 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1260 29),Z5425,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2041,Z6620,Z2041,Z2041⟩,⟨Z2869,(R (R Z7587 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u15 Z531 15),Z4415,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,(R Z5579 u112 112),Z1409,Z1409⟩,⟨(R u12 Z2249 12),Z6840,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3061 60),Z7803,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z959,(R Z4696 u112 112),Z959,Z959⟩,⟨Z1725,(R Z5810 u112 112),Z1725,Z1725⟩,⟨(R u49 Z2525 49),Z7092,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,Z5321,Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z6424,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z7495,Z2763,Z2763⟩⟩,⟨⟨(R Z269 u14 14),(R Z4047 u72 72),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1323,Z5452,Z1323,Z1323⟩,⟨Z2068,(R (R Z6687 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u49 Z2907 49),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z581 12),Z4477,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u96 Z1444 96),Z5641,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2318 109),Z6887,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z991,(R Z4789 u72 72),Z991,Z991⟩,⟨(R Z1788 u39 39),Z5964,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z7123,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1173 u24 24),(R Z5347 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1960,(R Z6488 u24 24),Z1960,Z1960⟩,⟨Z2783,Z7519,Z2783,Z2783⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4300,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1358 u94 94),Z5504,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u106 Z2182 106),Z6756,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2992 106),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4567,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5678,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6958 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3254⟩,⟨⟨Z1018,(R Z4812 u72 72),Z1018,Z1018⟩,⟨Z1822,Z6036,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7208,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,Z5386,Z1198,Z1198⟩,⟨(R u103 Z2011 103),Z6552,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2823 103),Z7548,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4370,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1388,Z5542,Z1388,Z1388⟩,⟨Z2224,Z6812,Z2224,Z2224⟩,⟨Z3038,(R (R Z7740 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z922,Z4605,Z922,Z922⟩,⟨(R u93 Z1592 93),Z5760,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨Z1034,(R Z4837 u72 72),Z1034,Z1034⟩,⟨Z1838,Z6152,Z1838,Z1838⟩,⟨Z2661,(R Z7308 u24 24),Z2661,Z2661⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1117 u24 24),(R Z4890 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1861,Z6260,Z1861,Z1861⟩,⟨Z2736,(R (R Z7352 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z195 1),(R Z4016 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5430,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,Z6636,Z2045,Z2045⟩,⟨Z2876,Z7618,Z2876,Z2876⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4420,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1413,Z5586,Z1413,Z1413⟩,⟨(R u12 Z2260 12),Z6856,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3068 60),(R (R Z7816 u64 64) u128 128),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z968,(R Z4705 u112 112),Z968,Z968⟩,⟨(R Z1736 u42 42),(R Z5853 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2529 49),Z7096,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u94 94),Z5328,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨Z2771,(R Z7503 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z290 78),Z4260,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1330,Z5472,Z1330,Z1330⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6704,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2934 113),(R Z7660 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4495 u112 112),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z5646 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6918,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z998,(R Z4795 u72 72),Z998,Z998⟩,⟨(R u103 Z1797 103),Z5988,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2577 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,Z5357,Z1180,Z1180⟩,⟨Z1969,Z6504,Z1969,Z1969⟩,⟨Z2787,Z7524,Z2787,Z2787⟩⟩,⟨⟨Z366,Z4311,Z366,Z366⟩,⟨Z1368,Z5512,Z1368,Z1368⟩,⟨(R (R u106 Z2187 106) u110 110),Z6768,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3002 60),Z7705,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4572 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5696,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2446,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2446,Z2446⟩,(R Z3261 u128 128)⟩,⟨⟨Z1022,(R Z4817 u72 72),Z1022,Z1022⟩,⟨Z1826,Z6060,Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R Z7230 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u96 Z1229 96),Z5404,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2016 103),Z6572,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),Z7555,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u78 Z491 78),Z4384,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1393,Z5549,Z1393,Z1393⟩,⟨Z2231,(R Z6819 u24 24),Z2231,Z2231⟩,⟨Z3044,(R (R Z7753 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z927,Z4619,Z927,Z927⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5779 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2512 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨Z1038,(R (R Z4844 u72 72) u112 112),Z1038,Z1038⟩,⟨Z1844,(R Z6188 u24 24),Z1844,Z1844⟩,⟨Z2670,Z7313,Z2670,Z2670⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z4862 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1849,Z6208,Z1849,Z1849⟩,⟨(R Z2678 u124 124),(R Z7320 u24 24),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z160,(R Z3990 u72 72),Z160,Z160⟩,⟨(R u96 Z1238 96),(R Z5411 u112 112),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u103 Z2024 103),Z6588,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2843,(R Z7571 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4403 u112 112),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1401,Z5557,Z1401,Z1401⟩,⟨Z2238,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z3049 u124 124),Z7771,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z934,Z4686,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5788,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z7082,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R (R Z4897 u72 72) u112 112),Z1122,Z1122⟩,⟨Z1866,(R (R Z6292 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2749,(R (R Z7394 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4031 u72 72) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5439,Z1304,Z1304⟩,⟨Z2050,Z6656,Z2050,Z2050⟩,⟨(R Z2887 u128 128),(R Z7636 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4450 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5612 u112 112),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2297 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7841 u64 64) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z982,Z4719,Z982,Z982⟩,⟨(R u106 Z1752 106),Z5862,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2550 113),(R Z7111 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5336,Z1160,Z1160⟩,⟨Z1945,(R Z6460 u24 24),Z1945,Z1945⟩,⟨Z2776,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z300,Z4277,Z300,Z300⟩,⟨Z1347,(R Z5494 u112 112),Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z6720,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z2959 60),(R Z7671 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4500,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6949,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨Z1009,(R Z4801 u72 72),Z1009,Z1009⟩,⟨(R u103 Z1809 103),Z6008,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),(R Z7176 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z5376,Z1187,Z1187⟩,⟨(R Z1976 u110 110),Z6524,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u103 Z2816 103),Z7533,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4332,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1380,Z5520,Z1380,Z1380⟩,⟨Z2209,(R Z6794 u24 24),Z2209,Z2209⟩,⟨(R u60 Z3007 60),Z7718,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z900,Z4588,Z900,Z900⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5703,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7015 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3327⟩,⟨⟨Z1027,(R Z4825 u72 72),Z1027,Z1027⟩,⟨Z1831,Z6084,Z1831,Z1831⟩,⟨(R u60 Z2639 60),Z7248,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4867 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z6228,Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z7335 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,(R Z3998 u72 72),Z183,Z183⟩,⟨(R Z1250 u72 72),Z5418,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u103 Z2028 103),Z6604,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7580,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4408,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1406,Z5575,Z1406,Z1406⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨(R u60 Z3055 60),Z7797,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z943,Z4692,Z943,Z943⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5806,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z7086,Z2522,Z2522⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z5313,Z1128,Z1128⟩,⟨Z1870,Z6408,Z1870,Z1870⟩,⟨Z2755,Z7491,Z2755,Z2755⟩⟩,⟨⟨Z251,(R Z4043 u72 72),Z251,Z251⟩,⟨Z1316,Z5448,Z1316,Z1316⟩,⟨(R u103 Z2057 103),(R (R Z6672 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2891 u128 128),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z575 12),Z4466,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5624,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2303 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7852 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z986,Z4732,Z986,Z986⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z7118,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),Z5342,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,(R Z6476 u24 24),Z1950,Z1950⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨(R Z323 u39 39),(R Z4294 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1354 u94 94),(R Z5499 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u106 Z2176 106),Z6742,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2989 106),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4555,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1492 93),Z5671,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6955,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1015 u24 24),(R (R Z4808 u72 72) u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1819,Z6024,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z7204,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1195,Z5381,Z1195,Z1195⟩,⟨(R u103 Z2008 103),Z6540,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2820,(R (R Z7545 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5528,Z1384,Z1384⟩,⟨Z2218,(R Z6806 u24 24),Z2218,Z2218⟩,⟨Z3012,(R (R Z7731 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z908,(R Z4602 u112 112),Z908,Z908⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5756 u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2505 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3335⟩,⟨⟨Z1031,(R (R Z4833 u72 72) u112 112),Z1031,Z1031⟩,⟨Z1835,Z6120,Z1835,Z1835⟩,⟨(R u60 Z2648 60),(R (R Z7289 u64 64) u128 128),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z4874 u72 72),Z1101,Z1101⟩,⟨Z1858,(R Z6248 u24 24),Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z7341 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4004 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1261 29),(R Z5426 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2042,Z6624,Z2042,Z2042⟩,⟨Z2870,Z7606,Z2870,Z2870⟩⟩,⟨⟨Z554,Z4416,Z554,Z554⟩,⟨Z1410,(R Z5580 u112 112),Z1410,Z1410⟩,⟨(R u60 Z2250 60),(R (R Z6847 u64 64) u128 128),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3062 60),Z7805,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z960,(R Z4702 u112 112),Z960,Z960⟩,⟨(R Z1733 u42 42),Z5812,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2526 49),Z7093,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,(R Z5322 u112 112),Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z6428,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,(R (R Z7500 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z281 78),(R Z4048 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1327,Z5453,Z1327,Z1327⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z6688 u64 64) u128 128),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u113 Z2921 113),(R Z7653 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z585 12),Z4489,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 Z1450 96),Z5642,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2319 109),(R Z6889 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z992,(R Z4790 u72 72),Z992,Z992⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z7126,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1175,Z5351,Z1175,Z1175⟩,⟨Z1962,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1962,Z1962⟩,⟨Z2784,Z7520,Z2784,Z2784⟩⟩,⟨⟨Z354,Z4306,Z354,Z354⟩,⟨(R Z1359 u94 94),Z5505,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6763 u64 64) u128 128),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2994 u124 124),Z7692,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5679,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6971 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1019,(R Z4813 u72 72),Z1019,Z1019⟩,⟨Z1823,Z6048,Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z7209,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,Z5388,Z1199,Z1199⟩,⟨(R u103 Z2012 103),Z6560,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2827 103),Z7550,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z459,Z4372,Z459,Z459⟩,⟨Z1389,Z5545,Z1389,Z1389⟩,⟨Z2225,Z6813,Z2225,Z2225⟩,⟨Z3041,Z7742,Z3041,Z3041⟩⟩,⟨⟨Z924,Z4608,Z924,Z924⟩,⟨(R u93 Z1594 93),(R Z5774 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z7039,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨Z1035,(R Z4839 u72 72),Z1035,Z1035⟩,⟨Z1840,(R (R Z6168 u64 64) u128 128),Z1840,Z1840⟩,⟨Z2664,Z7309,Z2664,Z2664⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1118 u24 24),(R Z4892 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1862,Z6264,Z1862,Z1862⟩,⟨Z2743,(R (R Z7361 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),(R Z4027 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5431,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2046,Z6640,Z2046,Z2046⟩,⟨Z2878,(R (R Z7622 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4422,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),Z5589,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6857,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3072 60),(R (R Z7817 u64 64) u128 128),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z969,(R Z4706 u112 112),Z969,Z969⟩,⟨(R Z1737 u42 42),(R Z5855 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2530 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u94 94),Z5330,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1936,Z6444,Z1936,Z1936⟩,⟨Z2772,(R Z7505 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z291 78),Z4266,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1335,(R Z5476 u112 112),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R Z7662 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4496 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1470 29),Z5648,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z6920 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z999,(R Z4797 u72 72),Z999,Z999⟩,⟨(R u103 Z1798 103),Z5992,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z5358 u112 112),Z1181,Z1181⟩,⟨(R Z1971 u110 110),Z6508,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2796,Z7525,Z2796,Z2796⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4312,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,Z5515,Z1369,Z1369⟩,⟨(R (R u106 Z2188 106) u110 110),Z6770,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3003 60),Z7706,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨Z1553,Z5697,Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z6987,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3263⟩,⟨⟨Z1023,(R Z4820 u72 72),Z1023,Z1023⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R Z7231 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1231,Z5406,Z1231,Z1231⟩,⟨(R u103 Z2019 103),Z6575,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),(R (R Z7556 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4385,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1394,Z5550,Z1394,Z1394⟩,⟨Z2234,(R Z6820 u24 24),Z2234,Z2234⟩,⟨Z3045,Z7754,Z3045,Z3045⟩⟩,⟨⟨Z930,Z4620,Z930,Z930⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5781 u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u113 Z2513 113),Z7054,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3382⟩,⟨⟨Z1039,(R Z4845 u72 72),Z1039,Z1039⟩,⟨Z1845,Z6192,Z1845,Z1845⟩,⟨Z2673,Z7314,Z2673,Z2673⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),(R (R Z4863 u72 72) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z6212,Z1851,Z1851⟩,⟨(R Z2679 u124 124),Z7323,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z161 12),(R Z3992 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1240,Z5413,Z1240,Z1240⟩,⟨(R u103 Z2025 103),Z6592,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2846,(R Z7572 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z512,(R Z4404 u112 112),Z512,Z512⟩,⟨Z1402,Z5558,Z1402,Z1402⟩,⟨Z2239,Z6829,Z2239,Z2239⟩,⟨(R Z3050 u124 124),(R (R Z7775 u64 64) u128 128),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z936,Z4687,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5802 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7083 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R Z4899 u72 72),Z1124,Z1124⟩,⟨Z1867,(R Z6356 u24 24),Z1867,Z1867⟩,⟨Z2750,(R (R Z7397 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4032 u72 72) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨(R Z2052 u39 39),Z6660,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2888 u128 128),(R Z7637 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4451 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1427 12),(R Z5620 u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2298 45),Z6869,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7842 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z983,Z4720,Z983,Z983⟩,⟨(R u106 Z1755 106),(R Z5864 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2551 113),(R Z7112 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,Z5338,Z1164,Z1164⟩,⟨Z1946,(R Z6464 u24 24),Z1946,Z1946⟩,⟨Z2777,Z7512,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z302 15),Z4278,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1348,Z5495,Z1348,Z1348⟩,⟨(R u106 Z2170 106),Z6734,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2978 106),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4507,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5667 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R Z1010 u24 24),(R Z4803 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1810 103),Z6012,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2589 49),Z7180,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R Z5377 u112 112),Z1190,Z1190⟩,⟨(R u103 Z2004 103),Z6528,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2817,Z7535,Z2817,Z2817⟩⟩,⟨⟨Z406,Z4336,Z406,Z406⟩,⟨Z1381,Z5523,Z1381,Z1381⟩,⟨Z2211,Z6795,Z2211,Z2211⟩,⟨(R u60 Z3008 60),(R (R Z7722 u64 64) u128 128),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z901,Z4599,Z901,Z901⟩,⟨(R u29 Z1568 29),Z5704,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7016,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z1028,(R Z4826 u72 72),Z1028,Z1028⟩,⟨Z1832,Z6092,Z1832,Z1832⟩,⟨(R u60 Z2642 60),(R (R Z7271 u64 64) u128 128),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z4870 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R (R Z6232 u64 64) u128 128),Z1855,Z1855⟩,⟨(R u113 Z2713 113),(R Z7336 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4000 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1254,Z5419,Z1254,Z1254⟩,⟨(R u103 Z2029 103),Z6608,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7582,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4413,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1407,Z5576,Z1407,Z1407⟩,⟨Z2247,Z6834,Z2247,Z2247⟩,⟨(R u60 Z3056 60),Z7800,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z953,(R Z4694 u112 112),Z953,Z953⟩,⟨Z1712,(R Z5807 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7088,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5315,Z1131,Z1131⟩,⟨Z1871,Z6412,Z1871,Z1871⟩,⟨Z2757,Z7492,Z2757,Z2757⟩⟩,⟨⟨Z259,(R Z4044 u72 72),Z259,Z259⟩,⟨Z1321,(R Z5449 u112 112),Z1321,Z1321⟩,⟨(R u103 Z2059 103),Z6676,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2892 u128 128),(R Z7643 u24 24),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z579 12),Z4468,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u96 Z1440 96),(R Z5638 u112 112),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2304 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z988,(R Z4785 u72 72),Z988,Z988⟩,⟨(R Z1786 u39 39),Z5956,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z7119,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),Z5343,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1953,(R Z6480 u24 24),Z1953,Z1953⟩,⟨Z2781,Z7517,Z2781,Z2781⟩⟩,⟨⟨(R u103 Z342 103),(R Z4295 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1355 u94 94),(R Z5501 u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u106 Z2177 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2990,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5675 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6956,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1016,(R Z4809 u72 72),Z1016,Z1016⟩,⟨Z1820,(R (R Z6028 u64 64) u128 128),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z7205,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1196,Z5384,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6544,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2821 103),Z7546,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5530,Z1385,Z1385⟩,⟨Z2220,Z6807,Z2220,Z2220⟩,⟨Z3018,(R (R Z7732 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z920,(R Z4603 u112 112),Z920,Z920⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5757,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2506 113),Z7024,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨Z1032,(R Z4834 u72 72),Z1032,Z1032⟩,⟨Z1836,Z6127,Z1836,Z1836⟩,⟨Z2651,(R (R Z7291 u64 64) u128 128),Z2651,Z2651⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z4875 u72 72),Z1114,Z1114⟩,⟨Z1859,Z6252,Z1859,Z1859⟩,⟨Z2731,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4012 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1278,Z5427,Z1278,Z1278⟩,⟨Z2043,(R (R Z6628 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2872,(R (R Z7611 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z558,Z4417,Z558,Z558⟩,⟨Z1411,Z5582,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6848,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3066 60),(R (R Z7807 u64 64) u128 128),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z962,(R Z4703 u112 112),Z962,Z962⟩,⟨(R Z1734 u42 42),Z5813,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2527 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5326,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6432,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R Z7501 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z282 78),Z4256,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1328,Z5464,Z1328,Z1328⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6696,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2928 113),(R Z7654 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4490,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5643 u112 112),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6890,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩,⟨⟨Z993,(R Z4793 u72 72),Z993,Z993⟩,⟨(R Z1791 u39 39),Z5980,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,(R (R Z7127 u64 64) u128 128),Z2575,Z2575⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1177,Z5353,Z1177,Z1177⟩,⟨Z1963,Z6496,Z1963,Z1963⟩,⟨Z2785,(R (R Z7521 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z357,Z4308,Z357,Z357⟩,⟨Z1360,Z5508,Z1360,Z1360⟩,⟨(R (R u106 Z2184 106) u110 110),Z6766,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2999,(R (R Z7696 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4570 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5693 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z6974 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1020,(R Z4814 u72 72),Z1020,Z1020⟩,⟨Z1824,Z6052,Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z7215 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z5389,Z1200,Z1200⟩,⟨(R u103 Z2013 103),Z6564,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),(R (R Z7551 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z462 12),Z4374,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1390,(R Z5546 u112 112),Z1390,Z1390⟩,⟨Z2229,(R (R Z6817 u64 64) u128 128),Z2229,Z2229⟩,⟨Z3042,Z7743,Z3042,Z3042⟩⟩,⟨⟨Z925,Z4615,Z925,Z925⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5775,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2510 113),(R Z7041 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨Z1036,(R Z4840 u72 72),Z1036,Z1036⟩,⟨Z1842,Z6172,Z1842,Z1842⟩,⟨Z2666,Z7310,Z2666,Z2666⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1119 u24 24),(R Z4893 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z6272,Z1863,Z1863⟩,⟨Z2744,(R (R Z7376 u64 64) u128 128),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z226 65),(R Z4028 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5434,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z6644,Z2047,Z2047⟩,⟨Z2879,(R (R Z7626 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z562 u76 76),Z4432,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1417 60),Z5592,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6858,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7822 u64 64) u128 128),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z979,(R Z4707 u112 112),Z979,Z979⟩,⟨(R u106 Z1749 106),(R Z5856 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2531 49),(R Z7107 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1146 u94 94),Z5331,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1937,(R (R Z6448 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2773,(R Z7506 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z292,Z4273,Z292,Z292⟩,⟨Z1337,Z5477,Z1337,Z1337⟩,⟨(R u109 Z2122 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z7665 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4497,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5649,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6946,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1003,(R Z4798 u72 72),Z1003,Z1003⟩,⟨Z1799,Z5996,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z5359,Z1183,Z1183⟩,⟨(R Z1972 u110 110),Z6512,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2802,Z7528,Z2802,Z2802⟩⟩,⟨⟨(R Z375 u16 16),Z4314,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1370,(R Z5516 u112 112),Z1370,Z1370⟩,⟨Z2189,Z6771,Z2189,Z2189⟩,⟨(R u60 Z3004 60),Z7709,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z894,Z4583,Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z5698 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),(R (R Z6991 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3317⟩,⟨⟨Z1024,(R (R Z4821 u72 72) u112 112),Z1024,Z1024⟩,⟨Z1828,Z6072,Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3886,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u96 Z1232 96),Z5407,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u103 Z2021 103),Z6576,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2835,(R (R Z7560 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u106 Z495 106),Z4388,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1395,Z5553,Z1395,Z1395⟩,⟨Z2235,(R Z6821 u24 24),Z2235,Z2235⟩,⟨(R Z3046 u124 124),(R (R Z7762 u64 64) u128 128),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z931,(R Z4675 u112 112),Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5782 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7056 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3384⟩,⟨⟨Z1040,(R Z4847 u72 72),Z1040,Z1040⟩,⟨Z1846,Z6196,Z1846,Z1846⟩,⟨(R Z2675 u124 124),Z7315,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4864 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,Z6216,Z1852,Z1852⟩,⟨(R Z2680 u124 124),(R (R Z7331 u64 64) u128 128),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z164,(R Z3994 u72 72),Z164,Z164⟩,⟨(R u96 Z1242 96),Z5414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u103 Z2026 103),Z6596,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2852,(R Z7576 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4405,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1403,(R Z5572 u112 112),Z1403,Z1403⟩,⟨Z2240,Z6831,Z2240,Z2240⟩,⟨Z3051,(R (R Z7781 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z941,Z4688,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5803,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z7084,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3395⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1125,(R Z4900 u72 72),Z1125,Z1125⟩,⟨Z1868,(R (R Z6400 u64 64) u128 128),Z1868,Z1868⟩,⟨Z2752,(R Z7489 u24 24),Z2752,Z2752⟩⟩,⟨⟨Z247,(R Z4036 u72 72),Z247,Z247⟩,⟨Z1309,Z5442,Z1309,Z1309⟩,⟨(R Z2053 u39 39),Z6664,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2889,(R Z7640 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u12 Z573 12),(R Z4452 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1428 60),Z5621,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7847 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z984,Z4730,Z984,Z984⟩,⟨(R u106 Z1758 106),(R Z5865 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2552 113),(R Z7116 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5339,Z1167,Z1167⟩,⟨Z1947,(R Z6468 u24 24),Z1947,Z1947⟩,⟨Z2778,Z7513,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z305 15),Z4280,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1349,Z5497,Z1349,Z1349⟩,⟨(R u106 Z2171 106),(R Z6736 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2979,(R Z7676 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4510,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),Z5668,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6952,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3211⟩,⟨⟨(R Z1011 u24 24),(R Z4804 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1815,Z6016,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z7187 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z5378,Z1192,Z1192⟩,⟨(R u103 Z2006 103),(R (R Z6532 u64 64) u128 128),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2818,Z7536,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),(R Z4350 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5526,Z1382,Z1382⟩,⟨Z2212,Z6800,Z2212,Z2212⟩,⟨(R u60 Z3009 60),(R (R Z7726 u64 64) u128 128),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z906,Z4600,Z906,Z906⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5707,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2490 49),Z7017,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3331⟩,⟨⟨Z1029,(R Z4829 u72 72),Z1029,Z1029⟩,⟨Z1833,Z6096,Z1833,Z1833⟩,⟨(R u60 Z2645 60),(R (R Z7277 u64 64) u128 128),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R Z4871 u72 72) u112 112),Z1091,Z1091⟩,⟨Z1856,Z6244,Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R Z7337 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4002 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z5422,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6616,Z2030,Z2030⟩,⟨Z2867,Z7583,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),Z4414,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1408,(R Z5577 u112 112),Z1408,Z1408⟩,⟨(R u60 Z2248 60),(R (R Z6838 u64 64) u128 128),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),(R (R Z7802 u64 64) u128 128),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z954,(R Z4695 u112 112),Z954,Z954⟩,⟨Z1724,(R Z5809 u112 112),Z1724,Z1724⟩,⟨(R u49 Z2524 49),Z7089,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z5317,Z1133,Z1133⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6416,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2762,Z7494,Z2762,Z2762⟩⟩,⟨⟨Z263,(R Z4046 u72 72),Z263,Z263⟩,⟨Z1322,Z5450,Z1322,Z1322⟩,⟨(R u103 Z2062 103),Z6680,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u49 Z2895 49),(R Z7646 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z580 12),Z4476,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1441,Z5639,Z1441,Z1441⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6884,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z989,(R Z4786 u72 72),Z989,Z989⟩,⟨(R Z1787 u39 39),Z5960,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z7122,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z1172 u24 24),Z5346,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,(R Z6484 u24 24),Z1957,Z1957⟩,⟨Z2782,Z7518,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z345 103),(R Z4296 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1356 u94 94),(R Z5502 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u106 Z2178 106),(R Z6752 u24 24),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2991 106),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4566,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5676,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6957,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3237⟩,⟨⟨Z1017,(R Z4811 u72 72),Z1017,Z1017⟩,⟨Z1821,Z6032,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z7206,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,(R Z5385 u112 112),Z1197,Z1197⟩,⟨(R u103 Z2010 103),Z6548,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2822,Z7547,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,⟨Z3037,Z7733,Z3037,Z3037⟩⟩,⟨⟨Z921,(R Z4604 u112 112),Z921,Z921⟩,⟨(R u93 Z1590 93),Z5759,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z7028,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3341⟩,⟨⟨Z1033,(R Z4836 u72 72),Z1033,Z1033⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,⟨Z2660,Z7307,Z2660,Z2660⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1116 u24 24),(R (R Z4889 u72 72) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z6256,Z1860,Z1860⟩,⟨Z2734,Z7345,Z2734,Z2734⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4015 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5429,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z6632,Z2044,Z2044⟩,⟨Z2873,(R (R Z7617 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4418,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1412,Z5583,Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R (R Z6855 u64 64) u128 128),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),(R (R Z7811 u64 64) u128 128),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z967,(R Z4704 u112 112),Z967,Z967⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z7095 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u94 94),Z5327,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6436,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,(R Z7502 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z283,Z4258,Z283,Z283⟩,⟨Z1329,(R Z5468 u112 112),Z1329,Z1329⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4492,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5645 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6903,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z997,(R (R Z4794 u72 72) u112 112),Z997,Z997⟩,⟨(R u103 Z1796 103),(R Z5984 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1179,Z5354,Z1179,Z1179⟩,⟨Z1966,Z6500,Z1966,Z1966⟩,⟨Z2786,Z7522,Z2786,Z2786⟩⟩,⟨⟨Z360,Z4310,Z360,Z360⟩,⟨Z1362,Z5509,Z1362,Z1362⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6767 u24 24),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3000 60),(R (R Z7704 u64 64) u128 128),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4571 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5694,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6975 u24 24),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1021,(R Z4816 u72 72),Z1021,Z1021⟩,⟨Z1825,(R Z6056 u24 24),Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z7227 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,(R Z5403 u112 112),Z1228,Z1228⟩,⟨(R u103 Z2015 103),(R (R Z6568 u64 64) u128 128),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),Z7552,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z473 12),Z4376,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1391,Z5547,Z1391,Z1391⟩,⟨Z2230,(R Z6818 u24 24),Z2230,Z2230⟩,⟨Z3043,(R (R Z7747 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z926,Z4616,Z926,Z926⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5777,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2511 113),Z7042,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩,⟨⟨Z1037,(R Z4843 u72 72),Z1037,Z1037⟩,⟨Z1843,Z6184,Z1843,Z1843⟩,⟨Z2667,Z7311,Z2667,Z2667⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R (R Z4894 u72 72) u112 112),Z1120,Z1120⟩,⟨Z1864,Z6284,Z1864,Z1864⟩,⟨Z2746,(R (R Z7382 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4029 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5437,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,Z6648,Z2048,Z2048⟩,⟨Z2882,(R Z7633 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4446,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1421 12),(R Z5593 u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u106 Z2270 106),(R (R Z6862 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7826 u64 64) u128 128),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z980,(R Z4708 u112 112),Z980,Z980⟩,⟨Z1750,Z5858,Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z7108 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u94 94),Z5334,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1940,(R Z6452 u24 24),Z1940,Z1940⟩,⟨Z2774,(R Z7509 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z293 78),Z4274,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨(R u106 Z2164 106),Z6713,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2946,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4498,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1474 29),Z5652,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z6947 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨Z1004,(R Z4799 u72 72),Z1004,Z1004⟩,⟨Z1800,Z6000,Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1184,Z5362,Z1184,Z1184⟩,⟨(R Z1974 u110 110),Z6516,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2810 u39 39),Z7529,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4316,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1374,Z5517,Z1374,Z1374⟩,⟨Z2197,(R (R Z6778 u64 64) u128 128),Z2197,Z2197⟩,⟨(R u60 Z3005 60),(R (R Z7711 u64 64) u128 128),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z897,Z4584,Z897,Z897⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5700 u112 112),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7001,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z1025,(R Z4822 u72 72),Z1025,Z1025⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,⟨Z2626,Z7240,Z2626,Z2626⟩,Z3595⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3986 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1234,(R Z5408 u112 112),Z1234,Z1234⟩,⟨(R u103 Z2022 103),Z6580,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R Z7567 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z502 78),Z4397,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1396,(R Z5554 u112 112),Z1396,Z1396⟩,⟨Z2236,(R Z6822 u24 24),Z2236,Z2236⟩,⟨(R Z3047 u124 124),Z7769,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z932,Z4679,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5784,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z7057,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3385⟩,⟨⟨Z1041,(R Z4848 u72 72),Z1041,Z1041⟩,⟨Z1847,Z6200,Z1847,Z1847⟩,⟨(R Z2676 u124 124),Z7316,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34357 ok34357)
