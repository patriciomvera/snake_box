import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889193596) (lf 57349) (lf 57349)) (node (lf 16308920467) (lf 1130538761970434152) (lf 16308920467) (lf 16308920467)) (lf 1098999269653250196) (lf 9298262528114529304756)) (node (node (lf 24740957888523) (lf 747682759421771784) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548467) (lf 9002947933666353479692) (lf 1548467) (lf 1548467)) (lf 15101304989) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 828747553519894548) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 107762206408726) (lf 125908377215173) (lf 125908377215173)) (lf 16577781959) (lf 3195205)) (node (node (lf 1044936279761125512) (lf 16845684774) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12249052440094493458500) (lf 8560172056890246201400) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 140203907735783) (lf 1474612))) (node (node (node (lf 4630618117) (lf 131953073193006) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 6493920521460625080328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553951382) (lf 136905775440087)) (node (node (lf 7527046286980775231620) (lf 747682759690207244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362575917) (lf 90169483231246) (lf 4362575917) (lf 4362575917)) (lf 139653010940118) (lf 3178761)) (node (node (lf 15033958556) (lf 1130500273559961622) (lf 15033958556) (lf 15033958556)) (node (lf 126457260597382) (lf 9002803831672416895012) (lf 126457260597382) (lf 126457260597382)) (lf 136905372803301) (lf 3277145)) (node (node (lf 11611185293) (lf 882806692436803640) (lf 11611185293) (lf 11611185293)) (node (lf 5436399631) (lf 9002902928456405270596) (lf 5436399631) (lf 5436399631)) (lf 1657386792662138960) (lf 112161729380396))) (node (node (node (lf 1006706695) (lf 9372062976718496792620) (lf 1006706695) (lf 1006706695)) (node (lf 135802505322647) (lf 7674638242969750470664) (lf 135802505322647) (lf 135802505322647)) (lf 991329) (lf 66528440393833)) (node (node (lf 46731190509587) (lf 10403020812) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992669) (lf 91269397528596) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3178789)) (node (node (lf 1324114369164197927) (lf 10067337238) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535120437257) (lf 9002902910864219226148) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787) (lf 3285391)) (node (node (lf 131404458745999) (lf 936856485035114564) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556937) (lf 127557308317776) (lf 123709085556937) (lf 123709085556937)) (lf 16443662515) (lf 100067638165556))) (node (node (node (lf 11208417415) (lf 7896107283534492270646) (lf 11208417415) (lf 11208417415)) (node (lf 11511308769138242404404) (lf 127552476479496) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 2056395) (lf 1121531563521933496)) (node (node (lf 100065692762246) (lf 1044920335231418382) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 7305649325995941199894) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3211569)) (node (node (lf 12416508041) (lf 1130504672680280102) (lf 12416508041) (lf 12416508041)) (node (lf 128106595131529) (lf 7305793455477668479024) (lf 128106595131529) (lf 128106595131529)) (lf 16980222125) (lf 3359103)) (node (node (lf 106114751783085) (lf 1130537660177088582) (lf 106114751783085) (lf 106114751783085)) (lf 64327135158341) (lf 139104664576213) (lf 112163608428616)))) (node (node (node (node (lf 1138821) (lf 9150395794262824747036) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 1130537662861443182) (lf 64325255864357) (lf 64325255864357)) (lf 7986667543) (lf 69827109511223)) (node (node (lf 9887797121270128132100) (lf 936833943771676680) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564851) (lf 134149814779916) (lf 1564851) (lf 1564851)) (lf 16980353229) (lf 1148555360443678942)) (node (node (lf 1269899) (lf 936833944576983060) (lf 1269899) (lf 1269899)) (node (lf 954875284611965060) (lf 9076843001849941131286) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908841) (lf 3342661)) (node (node (lf 11745468587) (lf 891809493645049904) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 108863999754296) (lf 114912724082885) (lf 114912724082885)) (lf 140203773452463) (lf 1671244))) (node (node (node (lf 9463472261) (lf 136351656640566) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 6493929528659879837704) (lf 1499191) (lf 1499191)) (lf 6510272597) (lf 140204310421687)) (node (node (lf 9597698182) (lf 1130511268005314572) (lf 9597698182) (lf 9597698182)) (node (lf 4094074909) (lf 107761669537806) (lf 4094074909) (lf 4094074909)) (lf 15101305041) (lf 3326217)) (node (node (lf 1315079681447600132) (lf 891797948437413910) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 44535120453701) (lf 7305739405685070168100) (lf 44535120453701) (lf 44535120453701)) (lf 16712016101) (lf 3375457)) (node (node (lf 26941189316623) (lf 936849887965347896) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054862) (lf 114362363281476) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16175194321) (lf 138550008840236))) (node (node (node (lf 2617368583) (lf 8855256906177794457646) (lf 2617368583) (lf 2617368583)) (node (lf 9076626847213796245654) (lf 8560117987306438590472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 104576584825608356753915930) (lf 8121147449)) (node (node (lf 46732801187861) (lf 738675560569667598) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592303) (lf 8781478922788425629716) (lf 4362592303) (lf 4362592303)) (lf 7852564517) (lf 3309861)) (node (node (lf 11745419399) (lf 828752501791981604) (lf 11745419399) (lf 11745419399)) (node (lf 7047094345) (lf 9076843009546522525732) (lf 7047094345) (lf 7047094345)) (lf 16980467917) (lf 3252619)) (node (node (lf 8781505959783715651726) (lf 1098986071620747332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131955422757064) (lf 9076897090125446414440) (lf 131955422757064) (lf 131955422757064)) (lf 9224480056519836713138) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 9372081002112122585152) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 7674512144379207122956) (lf 12953526455) (lf 12953526455)) (lf 6510321749) (lf 1040507)) (node (node (lf 117659959222406) (lf 1098963530759962638) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559225) (lf 7231871356900223533078) (lf 12953559225) (lf 12953559225)) (lf 7449927751) (lf 3408183)) (node (node (lf 11879620745) (lf 1130512369261789222) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 7674737344151785357360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135039063197843628) (lf 1277980)) (node (node (lf 132504104607919) (lf 16845946950) (lf 132504104607919) (lf 132504104607919)) (lf 7852433429) (lf 139104933028021) (lf 116561923440716)))) (node (node (node (node (lf 1204363) (lf 9150539909450900865052) (lf 1204363) (lf 1204363)) (node (lf 103916265447589) (lf 16846274670) (lf 103916265447589) (lf 103916265447589)) (lf 118211661586583) (lf 69826975031351)) (node (node (lf 95118293049477) (lf 10402988040) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466539) (lf 7305586271203111387150) (lf 1466539) (lf 1466539)) (lf 794719) (lf 9408965512754617893054)) (node (node (lf 10478164998020038606860) (lf 1098963531162615828) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 135249997512726) (lf 1630279) (lf 1630279)) (lf 13282196222757368004680) (lf 3293511)) (node (node (lf 1053937981860438154) (lf 1044931880975925296) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980237) (lf 9076843020541638803512) (lf 13758980237) (lf 13758980237)) (lf 1144046262788374702) (lf 1966192))) (node (node (node (lf 10000375941) (lf 138551887888456) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855638) (lf 9002686722688942260232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 794711) (lf 135805189939383)) (node (node (lf 10134659219) (lf 1130517865075179532) (lf 10134659219) (lf 10134659219)) (node (lf 8389107741) (lf 82473304375316) (lf 8389107741) (lf 8389107741)) (lf 1594336947366314084) (lf 3162383)) (node (node (lf 11611185285) (lf 1130531059885998102) (lf 11611185285) (lf 11611185285)) (node (lf 5436416071) (lf 101166076067876) (lf 5436416071) (lf 5436416071)) (lf 16712016073) (lf 3309923)) (node (node (lf 34637770711055) (lf 1071957876786708536) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 8560226107782356140102) (lf 7583965261) (lf 7583965261)) (lf 16175145169) (lf 105564793733166))) (node (node (node (lf 4765048839) (lf 8855355985369596788782) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 7674728314962298044424) (lf 35737953558581) (lf 35737953558581)) (lf 1810587) (lf 8121032761)) (node (node (lf 810733704834072708) (lf 1130500273023090702) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341871) (lf 9002947938064399990804) (lf 8523341871) (lf 8523341871)) (lf 15638241477) (lf 3227943)) (node (node (lf 127005875364007) (lf 1044925283906158628) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 101166210285606) (lf 114912455614661) (lf 114912455614661)) (lf 16175112397) (lf 3219847)) (node (node (lf 35737416622125) (lf 13154607172) (lf 35737416622125) (lf 35737416622125)) (lf 16309199059) (lf 68727597867061) (lf 136351656640566))) (node (node (node (lf 109960357789828) (lf 9371909869724328706120) (lf 109960357789828) (lf 109960357789828)) (node (lf 136902151184565) (lf 82472767504396) (lf 136902151184565) (lf 136902151184565)) (lf 8389369941) (lf 2089211)) (node (node (lf 188437) (lf 10403037198) (lf 188437) (lf 188437)) (node (lf 46734412161093) (lf 9076590800270807924758) (lf 46734412161093) (lf 46734412161093)) (lf 6912794663) (lf 3473723)) (node (node (lf 15637717129) (lf 1130531060959739942) (lf 15637717129) (lf 15637717129)) (node (lf 630859) (lf 8560226095687728234544) (lf 630859) (lf 630859)) (lf 8523751535) (lf 100066027552796)) (node (node (lf 16174817457) (lf 1130537660848177232) (lf 16174817457) (lf 16174817457)) (lf 134704470319253) (lf 139104664461525) (lf 136353669906516)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025301) (lf 16510050422) (lf 134702591025301) (lf 134702591025301)) (lf 135804653068439) (lf 136905775538359)) (node (node (lf 774704907278172292) (lf 698139315498287116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2056363) (lf 6125057700878335901710) (lf 2056363) (lf 2056363)) (lf 1040479) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 738675561106538518) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 9002758795676143108132) (lf 118210990497927) (lf 118210990497927)) (lf 132506789404873) (lf 3359055)) (node (node (lf 11611234469) (lf 1130537658700693552) (lf 11611234469) (lf 11611234469)) (node (lf 14832738501) (lf 134152767569976) (lf 14832738501) (lf 14832738501)) (lf 62129856913489) (lf 95669054717996))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 91268592222216) (lf 135802102669479) (lf 135802102669479)) (lf 794709) (lf 9150697582724241866934)) (node (node (lf 14161207443) (lf 1098963530625744908) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 7305649324896429572116) (lf 16980123837) (lf 16980123837)) (lf 1925351) (lf 3440925)) (node (node (lf 1026919682631049348) (lf 1130537656955863062) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4899528713) (lf 9076680879959936892964) (lf 4899528713) (lf 4899528713)) (lf 1958123) (lf 3260777)) (node (node (lf 131403519221903) (lf 12349300792) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 127556637229126) (lf 53331750395977) (lf 53331750395977)) (lf 1990771) (lf 131953073193006))) (node (node (node (lf 13355786375) (lf 7896107282434980642868) (lf 13355786375) (lf 13355786375)) (node (lf 8120639543) (lf 8560181037701221892104) (lf 8120639543) (lf 8120639543)) (lf 1826971) (lf 136905641238713)) (node (node (lf 7822230220957683957892) (lf 1130511268139532302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292335) (lf 135249863294996) (lf 12819292335) (lf 12819292335)) (lf 16443547845) (lf 3375405)) (node (node (lf 15637733541) (lf 11007123492) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614601) (lf 108862791794726) (lf 114912455614601) (lf 114912455614601)) (lf 16174915757) (lf 3441021)) (node (node (lf 1369155862660497452) (lf 1044943975603830854) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 16309182611) (lf 112434528969722038816768052) (lf 116561118134336))) (node (node (node (lf 13624254603) (lf 698134917183275016) (lf 13624254603) (lf 13624254603)) (node (lf 516147) (lf 101164465455116) (lf 516147) (lf 516147)) (lf 8389369885) (lf 14020088513050675216444)) (node (node (lf 3825377289) (lf 747682760227078164) (lf 3825377289) (lf 3825377289)) (node (lf 11953940565911115702276) (lf 7674674279463350894614) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15638257831) (lf 3473729)) (node (node (lf 15637880969) (lf 1130537658029604902) (lf 15637880969) (lf 15637880969)) (node (lf 15772246155) (lf 134152230699056) (lf 15772246155) (lf 15772246155)) (lf 8523735143) (lf 138548935098396)) (node (node (lf 12148170899) (lf 1071984265065775208) (lf 12148170899) (lf 12148170899)) (lf 1098999269653364932) (lf 9298276040563618513108) (lf 136354475212896))))) (node (node (node (node (node (lf 90119) (lf 109961632350236) (lf 90119) (lf 90119)) (node (lf 1089971177462849682) (lf 15570526312) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1761367) (lf 9298276040562678857908)) (node (node (lf 42333143932939) (lf 828747552714588168) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548459) (lf 114358605185036) (lf 1548459) (lf 1548459)) (lf 14832804045) (lf 14093884496544902529086)) (node (node (lf 237595) (lf 882790749048438804) (lf 237595) (lf 237595)) (node (lf 125908377247941) (lf 8560181045397803286550) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 3227973)) (node (node (lf 1044936280432230536) (lf 1130504673351368752) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 100344237589254090412032012) (lf 107764488110136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507192058031) (lf 1490998))) (node (node (node (lf 2483200005) (lf 139649654702126) (lf 2483200005) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 8781316786604770230280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108003719927611542) (lf 136905775440055)) (node (node (lf 918828892453707908) (lf 792718755963994124) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362575901) (lf 91268994875406) (lf 4362575901) (lf 4362575901)) (lf 1843297) (lf 3211529)) (node (node (lf 15033958556) (lf 1130504671606538262) (lf 15033958556) (lf 15033958556)) (node (lf 1035945575462789254) (lf 9076590807967389319204) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132506789388489) (lf 3359067)) (node (node (lf 6936768500368374268044) (lf 1130511270958104632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747471) (lf 108864805060676) (lf 7449747471) (lf 7449747471)) (lf 13577312605488242360368) (lf 116559775957036))) (node (node (node (lf 1543577607) (lf 7379517380278345973806) (lf 1543577607) (lf 1543577607)) (node (lf 135801968320663) (lf 8560081958509419560968) (lf 135801968320663) (lf 135801968320663)) (lf 991305) (lf 8121147509)) (node (node (lf 3557007381) (lf 698139315632504846) (lf 3557007381) (lf 3557007381)) (node (lf 16980091053) (lf 6789194534027151147028) (lf 16980091053) (lf 16980091053)) (lf 7047258181) (lf 3195173)) (node (node (lf 1324114368627269638) (lf 16845553686) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7047028805) (lf 9076689887159191650340) (lf 7047028805) (lf 7047028805)) (lf 16980517099) (lf 3457393)) (node (node (lf 7010555477762724118670) (lf 1044942876092203076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 130855843250256) (lf 132505178579145) (lf 132505178579145)) (lf 16577880275) (lf 112162266251316))) (node (node (node (lf 13355901063) (lf 9371846809433940754486) (lf 13355901063) (lf 13355901063)) (node (lf 106115288719541) (lf 134149546344456) (lf 106115288719541) (lf 106115288719541)) (lf 1663131) (lf 136905708339384)) (node (node (lf 117657878806662) (lf 1130531059349127182) (lf 117657878806662) (lf 117657878806662)) (node (lf 1441187619047702584) (lf 9076536757075279380502) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986815079) (lf 3244337)) (node (node (lf 15637880999) (lf 882796796832153638) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035209) (lf 8560172052492199690288) (lf 128107132035209) (lf 128107132035209)) (lf 1135039063198040268) (lf 3383707)) (node (node (lf 132503030849709) (lf 1107994370387132486) (lf 132503030849709) (lf 132503030849709)) (lf 6241820741) (lf 139104664576181) (lf 116561655005256)))) (node (node (node (node (lf 1204357) (lf 9297969746852769595420) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 1108016360619688046) (lf 64324987297813) (lf 64324987297813)) (lf 65426781003847) (lf 66528440148023)) (node (node (lf 95118293049483) (lf 1044920334828765192) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564843) (lf 135249326424076) (lf 1564843) (lf 1564843)) (lf 14832738461) (lf 1148555360443678910)) (node (node (lf 1286173) (lf 1044920335634071572) (lf 1286173) (lf 1286173)) (node (lf 1026932878649892996) (lf 127553416003606) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 108807751488355205487820872) (lf 3162439)) (node (node (lf 11611234443) (lf 1130512369932877872) (lf 11611234443) (lf 11611234443)) (node (lf 14027432139) (lf 8560226100085774745656) (lf 14027432139) (lf 14027432139)) (lf 1144046262788374758) (lf 1736788))) (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (node (lf 31339772698647) (lf 7674521149379438624776) (lf 31339772698647) (lf 31339772698647)) (lf 8120885333) (lf 140204310323415)) (node (node (lf 11678113930) (lf 891797947766325260) (lf 11678113930) (lf 11678113930)) (node (lf 8389107765) (lf 9076689875064563744782) (lf 8389107765) (lf 8389107765)) (lf 123709958095056) (lf 3195149)) (node (node (lf 1315106069726666756) (lf 1130512368188047382) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4899528773) (lf 8560118002699601379364) (lf 4899528773) (lf 4899528773)) (lf 136905372803273) (lf 3408225)) (node (node (lf 61026184060967) (lf 1130517868027969592) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 9003056050843736145988) (lf 1712209) (lf 1712209)) (lf 16175194289) (lf 139649520484396))) (node (node (node (lf 4764852231) (lf 7527172397661583638574) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651826838) (lf 8781478916191355863048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827037) (lf 8121131113)) (node (node (lf 117108525670547) (lf 747682759824424974) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523358271) (lf 101165002326036) (lf 8523358271) (lf 8523358271)) (lf 6778560549) (lf 3326245)) (node (node (lf 15503581351) (lf 882795697320525860) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 127554355527716) (lf 5436416009) (lf 5436416009)) (lf 16980467885) (lf 3277175)) (node (node (lf 8781505959783715618958) (lf 1130537660042870852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429430984) (lf 134155988795496) (lf 131956429430984) (lf 131956429430984)) (lf 2007157) (lf 139650057355316))) (node (node (node (lf 1188989884648439812) (lf 7896161336625625464904) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 136902151184567) (lf 81373255860236) (lf 136902151184567) (lf 136902151184567)) (lf 6510321741) (lf 1007731)) (node (node (lf 963870385950048390) (lf 1130537656418992142) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526449) (lf 91269531746326) (lf 12953526449) (lf 12953526449)) (lf 7449927719) (lf 3277113)) (node (node (lf 15637815461) (lf 936839992360697894) (lf 15637815461) (lf 15637815461)) (node (lf 1044945627757707400) (lf 8560181059691454447664) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1135035764260307116) (lf 94568469331996)) (node (node (lf 12953460909) (lf 1044949473161969744) (lf 12953460909) (lf 12953460909)) (lf 64327135043605) (lf 136905641205973) (lf 131955086458956)))) (node (node (node (node (lf 80273610948740) (lf 9298113862040845713436) (lf 80273610948740) (lf 80273610948740)) (node (lf 103916265447573) (lf 1130538762775740532) (lf 103916265447573) (lf 103916265447573)) (lf 135804116164759) (lf 113038991888536552793096246)) (node (node (lf 112710479093893) (lf 16845438984) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466523) (lf 8559964868217642598414) (lf 1466523) (lf 1466523)) (lf 8523620447) (lf 3187075)) (node (node (lf 10537312397) (lf 1107970730417373204) (lf 10537312397) (lf 10537312397)) (node (lf 5839069255) (lf 6789149506826970382372) (lf 5839069255) (lf 5839069255)) (lf 13282196226605860044872) (lf 3342663)) (node (node (lf 1417261) (lf 1130531061630828592) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 127555697705016) (lf 14027432133) (lf 14027432133)) (lf 1144046262788341934) (lf 2031736))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 93696104703966975552176150) (lf 9076473698983914684424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8120885321) (lf 9372063017957968363734)) (node (node (lf 12013707411) (lf 1044920335097200652) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 6125057704176870785044) (lf 12953559221) (lf 12953559221)) (lf 1892581) (lf 3244303)) (node (node (lf 15369347237) (lf 1071941933532561430) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 7305793448880598712356) (lf 57729796874311) (lf 57729796874311)) (lf 9150666052579048063176) (lf 3178857)) (node (node (lf 61026049777679) (lf 1130534360702631992) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 9002947965552190685254) (lf 6510223433) (lf 6510223433)) (lf 16174948529) (lf 109962840309806))) (node (node (node (lf 9597689991) (lf 7084369478396991160372) (lf 9597689991) (lf 9597689991)) (node (lf 3825655861) (lf 8560172030501967134728) (lf 3825655861) (lf 3825655861)) (lf 1827027) (lf 136905775554793)) (node (node (lf 954848892909928580) (lf 828747553117241358) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 114359142055956) (lf 12953575607) (lf 12953575607)) (lf 2007269) (lf 3260711)) (node (node (lf 1035927981531652230) (lf 1071946881670430756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 9076680881059448520742) (lf 128106595147973) (lf 128106595147973)) (lf 16175112365) (lf 3375485)) (node (node (lf 62125695688749) (lf 16845930564) (lf 62125695688749) (lf 62125695688749)) (lf 14295916691) (lf 66528305913909) (lf 138550679928886))) (node (node (node (lf 1006739467) (lf 9298113888429124780108) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 91268860657676) (lf 16711622837) (lf 16711622837)) (lf 6241820701) (lf 2056435)) (node (node (lf 3825393673) (lf 16845488142) (lf 3825393673) (lf 3825393673)) (node (lf 11953868503918762827780) (lf 96767089967126) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16040927463) (lf 3350935)) (node (node (lf 12416589961) (lf 1071947981182058534) (lf 12416589961) (lf 12416589961)) (node (lf 7181279307) (lf 114361021104176) (lf 7181279307) (lf 7181279307)) (lf 69826572574767) (lf 105563585773596)) (node (node (lf 1080969475564880044) (lf 1130538760359821392) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 134705007206597) (lf 139104664461493) (lf 138552693194836)))) (node (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 16846340214) (lf 134702322458773) (lf 134702322458773)) (lf 135804116066455) (lf 140204444672231)) (node (node (lf 918820095354028164) (lf 698140415009931276) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056347) (lf 7231862345302922264590) (lf 2056347) (lf 2056347)) (lf 15101321431) (lf 3482023)) (node (node (lf 15101075613) (lf 747682760361295894) (lf 15101075613) (lf 15101075613)) (node (lf 127007083520135) (lf 9076545771971115532324) (lf 127007083520135) (lf 127007083520135)) (lf 16175145191) (lf 3211601)) (node (node (lf 11611234445) (lf 1130538758212337712) (lf 11611234445) (lf 11611234445)) (node (lf 13758931085) (lf 135252279214136) (lf 13758931085) (lf 13758931085)) (lf 62129856913457) (lf 98967589650476))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669463) (lf 6789194527430081380360) (lf 135802102669463) (lf 135802102669463)) (lf 696393) (lf 9372063017957162926262)) (node (node (lf 14161436819) (lf 1130537656284774412) (lf 14161436819) (lf 14161436819)) (node (lf 12685058221) (lf 8560027921910960783380) (lf 12685058221) (lf 12685058221)) (lf 1990887) (lf 3473693)) (node (node (lf 1368103) (lf 1130538756467507222) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 107763145932836) (lf 57729259986953) (lf 57729259986953)) (lf 1925323) (lf 3309929)) (node (node (lf 105015105872015) (lf 16845832248) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 134153707094086) (lf 62128917192781) (lf 62128917192781)) (lf 7986913395) (lf 136351119769646))) (node (node (node (lf 10134610055) (lf 7822338320538517733428) (lf 10134610055) (lf 10134610055)) (node (lf 4362543157) (lf 108860778528776) (lf 4362543157) (lf 4362543157)) (lf 1728715) (lf 136905708437736)) (node (node (lf 954862087519248516) (lf 891797947900542990) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 17114325175) (lf 6125057705276382412822) (lf 17114325175) (lf 17114325175)) (lf 16443547813) (lf 3457325)) (node (node (lf 12416589991) (lf 16845668388) (lf 12416589991) (lf 12416589991)) (node (lf 128106595147913) (lf 114360350015526) (lf 128106595147913) (lf 128106595147913)) (lf 16980418765) (lf 3473789)) (node (node (lf 1369155863667154990) (lf 1130531063107223622) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1089988771796639890) (lf 139104933028083) (lf 131954281152576))) (node (node (node (lf 13624270987) (lf 698136016694919176) (lf 13624270987) (lf 13624270987)) (node (lf 516139) (lf 7674728317161321299980) (lf 516139) (lf 516139)) (lf 15101305045) (lf 1711436586065559612)) (node (node (lf 172041) (lf 1130494775867523092) (lf 172041) (lf 172041)) (node (lf 117111747322053) (lf 8560117995003019984918) (lf 117111747322053) (lf 117111747322053)) (lf 16577847527) (lf 3522881)) (node (node (lf 828759099600830600) (lf 1107976778201088038) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128656552321162) (lf 135251742343216) (lf 128656552321162) (lf 128656552321162)) (lf 8523735087) (lf 139648446742556)) (node (node (lf 16308936883) (lf 1130534363923857512) (lf 16308936883) (lf 16308936883)) (lf 990909030104334484) (lf 9298276040563618513076) (lf 138554572243056))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7527082315773431414812) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1482805) (lf 16846225512) (lf 1482805) (lf 1482805)) (lf 7986667591) (lf 2023543)) (node (node (lf 42334217805837) (lf 882790748243132424) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548443) (lf 127552744914956) (lf 1548443) (lf 1548443)) (lf 16980353237) (lf 14093884496544902398014)) (node (node (lf 1286299) (lf 891797948303196180) (lf 1286299) (lf 1286299)) (node (lf 117111747289221) (lf 108861718052886) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 3260741)) (node (node (lf 1044936280432214152) (lf 882802294390292528) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12249052440094493458444) (lf 7674737348549831868472) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 140203907735727) (lf 1572928))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 81372987424776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568553853078) (lf 136905775308983)) (node (node (lf 1215997189164187654) (lf 828747552983023628) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8389140541) (lf 96766553096206) (lf 8389140541) (lf 8389140541)) (lf 1585320401457348688) (lf 3227913)) (node (node (lf 1835200) (lf 882790749182656534) (lf 1835200) (lf 1835200)) (node (lf 126458200121478) (lf 96768029491236) (lf 126458200121478) (lf 126458200121478)) (lf 16175145189) (lf 3473755)) (node (node (lf 1433647) (lf 891813891691561016) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 8560226106682844512324) (lf 7449665551) (lf 7449665551)) (lf 13577312605488242360368) (lf 131952938975276))) (node (node (node (lf 2617319431) (lf 7896026214343152943150) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 7231952413996934955016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12691900407449786155080) (lf 8121147497)) (node (node (lf 5704491029) (lf 698140415144149006) (lf 5704491029) (lf 5704491029)) (node (lf 16980091037) (lf 96766955749396) (lf 16980091037) (lf 16980091037)) (lf 7047258149) (lf 3227941)) (node (node (lf 1324114369164140550) (lf 747687708499165220) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 4899512329) (lf 108862657576996) (lf 4899512329) (lf 4899512329)) (lf 16175161549) (lf 3482023)) (node (node (lf 8781505959783715651750) (lf 1071964473856475204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 134154378182736) (lf 132506252353741) (lf 132506252353741)) (lf 16577880243) (lf 116560312827956))) (node (node (node (lf 13356032135) (lf 9150548930943806783542) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 78074720927756) (lf 12416639157) (lf 12416639157)) (lf 9224371956932425629850) (lf 136905574121656)) (node (node (lf 117659959222418) (lf 1071941932995690510) (lf 117659959222418) (lf 117659959222418)) (node (lf 1441187619047702576) (lf 90170020102166) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7047274567) (lf 3309873)) (node (node (lf 15637733513) (lf 1130511269750145062) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747652) (lf 8781532981377116962864) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1135039063198040236) (lf 3408255)) (node (node (lf 12953460911) (lf 1130538759688732742) (lf 12953460911) (lf 12953460911)) (lf 7852433477) (lf 139104933028069) (lf 117661166649416)))) (node (node (node (node (lf 1138823) (lf 7527172387765978988572) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 1130538762373087342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426780905495) (lf 69826975260727)) (node (node (lf 112710479093899) (lf 1071941932593037320) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564827) (lf 6051198666989325418510) (lf 1564827) (lf 1564827)) (lf 16980353181) (lf 1148555360443547838)) (node (node (lf 10478164980977407000588) (lf 1071941933398343700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404100) (lf 130851950936086) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13282196226605860044900) (lf 3211591)) (node (node (lf 15772000427) (lf 936845489918836784) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 114361557975096) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762366017710) (lf 1753174))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (node (lf 65424767508519) (lf 8559964864919107715080) (lf 65424767508519) (lf 65424767508519)) (lf 712789) (lf 140204310323383)) (node (node (lf 11678113926) (lf 1130512367516958732) (lf 11678113926) (lf 11678113926)) (node (lf 4094009373) (lf 114358739402766) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3244301)) (node (node (lf 1315106070263537668) (lf 936833944711200790) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729259987013) (lf 9002839860469435924516) (lf 57729259987013) (lf 57729259987013)) (lf 16712081641) (lf 3162467)) (node (node (lf 61026184060943) (lf 1044936279022436408) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448841) (lf 127556503011396) (lf 5436448841) (lf 5436448841)) (lf 132507192074449) (lf 98967723868206))) (node (node (node (lf 2617434119) (lf 8855337970971087274030) (lf 2617434119) (lf 2617434119)) (node (lf 9076653868811560468630) (lf 101164197019656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 66528306077753)) (node (node (lf 117108525670533) (lf 1130494775464869902) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309039) (lf 107762072190996) (lf 4228309039) (lf 4228309039)) (lf 1908965) (lf 3162407)) (node (node (lf 12282290311) (lf 891802896575283236) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 130852890460196) (lf 57729796874249) (lf 57729796874249)) (lf 15772262573) (lf 3449251)) (node (node (lf 8781505959233624260750) (lf 1107993270875504708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 135255500439656) (lf 5839167571) (lf 5839167571)) (lf 66528306159701) (lf 105565330604086))) (node (node (node (lf 13490004103) (lf 9150548940839411433544) (lf 13490004103) (lf 13490004103)) (node (lf 16711622839) (lf 6789077436038792790028) (lf 16711622839) (lf 16711622839)) (lf 8389402717) (lf 1007723)) (node (node (lf 1543675913) (lf 1107970730014720014) (lf 1543675913) (lf 1543675913)) (node (lf 869299194305118384) (lf 7305703369191469744150) (lf 869299194305118384) (lf 869299194305118384)) (lf 7986798663) (lf 3359035)) (node (node (lf 12416491657) (lf 1130517866820010022) (lf 12416491657) (lf 12416491657)) (node (lf 1044949476249747592) (lf 9076689893756261417008) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135039062795190444) (lf 95667980976156)) (node (node (lf 16174686381) (lf 1071971070926241872) (lf 16174686381) (lf 16174686381)) (lf 134704470319301) (lf 136905641205941) (lf 136353133035596)))) (node (node (node (node (lf 1089541) (lf 9298275991627431346204) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 16375832692) (lf 101716973625493) (lf 101716973625493)) (lf 135804653068487) (lf 140204444672243)) (node (node (lf 112711552835717) (lf 698136016963354636) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056371) (lf 9076473702282449567758) (lf 2056371) (lf 2056371)) (lf 778327) (lf 3195139)) (node (node (lf 12684861589) (lf 1130538756333289492) (lf 12684861589) (lf 12684861589)) (node (lf 12027736550504451858438) (lf 7305658340891777351716) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 13282196226605860028488) (lf 3391821)) (node (node (lf 26941055082509) (lf 1071953478740197424) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 130854232637496) (lf 114912724033677) (lf 114912724033677)) (lf 1144045712696983726) (lf 2064508))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407757334) (lf 82472499068936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 712777) (lf 9372063017957968363702)) (node (node (lf 14161191059) (lf 1071941932861472780) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 6493992585651732906004) (lf 12953559213) (lf 12953559213)) (lf 1925349) (lf 3375389)) (node (node (lf 12148056197) (lf 1130534358420930582) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 8560172045895129923620) (lf 44535120453641) (lf 44535120453641)) (lf 1925227) (lf 3211625)) (node (node (lf 91277957943850287122169870) (lf 1098979474550980664) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965257) (lf 114362497499206) (lf 7583965257) (lf 7583965257)) (lf 132506789224625) (lf 112161863598126))) (node (node (node (lf 10134560903) (lf 9150404814656219037748) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136309) (lf 107761266884616) (lf 66524279136309) (lf 66524279136309)) (lf 1827019) (lf 136905775554745)) (node (node (lf 954862087519248530) (lf 1130504671069667342) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575599) (lf 127553281785876) (lf 12953575599) (lf 12953575599)) (lf 1876165) (lf 3309863)) (node (node (lf 12416508069) (lf 1098968479434702884) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 107763280150566) (lf 110514274869385) (lf 110514274869385)) (lf 16980517069) (lf 3391869)) (node (node (lf 62126769446959) (lf 936857584546742342) (lf 62126769446959) (lf 62126769446959)) (lf 16309215443) (lf 68727329169461) (lf 139650191573046))) (node (node (node (lf 9597722763) (lf 96767426125872) (lf 9597722763) (lf 9597722763)) (node (lf 16711688377) (lf 96766418878476) (lf 16711688377) (lf 16711688377)) (lf 8389369933) (lf 2056427)) (node (node (lf 188425) (lf 698140415546802196) (lf 188425) (lf 188425)) (node (lf 11953940561512800755716) (lf 7231952421693516349462) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577798375) (lf 3375425)) (node (node (lf 15637881009) (lf 1130534359494672422) (lf 15637881009) (lf 15637881009)) (node (lf 15772262603) (lf 127555160834096) (lf 15772262603) (lf 15772262603)) (lf 7584210991) (lf 116558702215196)) (node (node (lf 3691421747) (lf 13959913552) (lf 3691421747) (lf 3691421747)) (lf 121510330671253) (lf 139104664330421) (lf 139652204838996)))) (node (node (node (node (lf 4630585349) (lf 139649520484396) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 5534662808028219293704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553951430) (lf 140204444672215)) (node (node (lf 918828891447050372) (lf 1130485979237498892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150015983770) (lf 9002749776382260445198) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114603743) (lf 3514795)) (node (node (lf 1573020) (lf 1130494776001740822) (lf 1573020) (lf 1573020)) (node (lf 126458200129735) (lf 91270471270436) (lf 126458200129735) (lf 126458200129735)) (lf 136904835915977) (lf 3244369)) (node (node (lf 11879686285) (lf 11812429872) (lf 11879686285) (lf 11879686285)) (node (lf 8117504253868195217548) (lf 7674737355146901635140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856716849) (lf 105564659515436))) (node (node (node (lf 7231862348606289805445) (lf 139654620758136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617327796375) (lf 7231916385199915925512) (lf 100617327796375) (lf 100617327796375)) (lf 991317) (lf 9372058511608756486326)) (node (node (lf 7748434236364146507923) (lf 1107970729880502284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 9076536755975767752724) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 3490077)) (node (node (lf 30239724199943) (lf 10066550806) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416069) (lf 8560181053094384680996) (lf 5436416069) (lf 5436416069)) (lf 1925291) (lf 3342697)) (node (node (lf 131404458746023) (lf 891820488761327684) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192777) (lf 135253218738246) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 138550143057966))) (node (node (node (lf 11208351879) (lf 9372080995515052818484) (lf 11208351879) (lf 11208351879)) (node (lf 8120639541) (lf 8560226073697495678984) (lf 8120639541) (lf 8120639541)) (lf 2056403) (lf 1121531563521933496)) (node (node (lf 1237015) (lf 1130512367651176462) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 6493992586751244533782) (lf 17114325167) (lf 17114325167)) (lf 15369543845) (lf 3457327)) (node (node (lf 11879637129) (lf 792724804284579878) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035269) (lf 130853024677926) (lf 128107132035269) (lf 128107132035269)) (lf 16980418733) (lf 3506557)) (node (node (lf 1369155863667154988) (lf 1071965573368102982) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1744981) (lf 136905641320661) (lf 136352327729216))) (node (node (node (lf 7453250302387237781643) (lf 698139315229851656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558540946620442) (lf 107761535320076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15101305037) (lf 1139548161054572732)) (node (node (lf 466965) (lf 792718756500865044) (lf 466965) (lf 466965)) (node (lf 125907840344261) (lf 9076626829067826954262) (lf 125907840344261) (lf 125907840344261)) (lf 16040911047) (lf 3547567)) (node (node (lf 1044936280432230564) (lf 1130538757541249062) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 7305793459875714990136) (lf 1679437) (lf 1679437)) (lf 140203907735787) (lf 1409068)) (node (node (lf 12282388627) (lf 1099005862830047336) (lf 12282388627) (lf 12282388627)) (lf 1098999269653364884) (lf 9298276040563618382004) (lf 138555109113976))))) (node (node (node (node (node (lf 1106053) (lf 7822230220953321111580) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 1099009161364930670) (lf 31339638464533) (lf 31339638464533)) (lf 5839052823) (lf 69827109511255)) (node (node (lf 9887652997285959254020) (lf 891797947497889800) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2056381) (lf 130851279847436) (lf 2056381) (lf 2056381)) (lf 14832803997) (lf 14093884496544365527102)) (node (node (lf 1269907) (lf 1130512368053829652) (lf 1269907) (lf 1269907)) (node (lf 1026937276964864197) (lf 114359276273686) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9076870068535266164902) (lf 3293509)) (node (node (lf 3154485291) (lf 1130511270421233712) (lf 3154485291) (lf 3154485291)) (node (lf 12249052438445024641036) (lf 9076689898154307928120) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 140203773485231) (lf 1638472))) (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 6124994647185017716744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076798001593970114710) (lf 140204310421719)) (node (node (lf 95667109314694) (lf 882790748511567884) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094074925) (lf 101164599672846) (lf 4094074925) (lf 4094074925)) (lf 15101321425) (lf 3293449)) (node (node (lf 1351717) (lf 1130511268676403222) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7231952429390097743908) (lf 1646665) (lf 1646665)) (lf 136904835899593) (lf 3318163)) (node (node (lf 26941189349415) (lf 1130512370469748792) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879407054918) (lf 9002947964452679057476) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16175194345) (lf 136350985551916))) (node (node (node (lf 4764803079) (lf 8264961095818015064110) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 7674674271766769500168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778333) (lf 66528440295481)) (node (node (lf 5704687637) (lf 1130485979371716622) (lf 5704687637) (lf 5704687637)) (node (lf 4362592311) (lf 7674674278363839266836) (lf 4362592311) (lf 4362592311)) (lf 7852564549) (lf 3260709)) (node (node (lf 12282355879) (lf 792723704772952100) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 114360215797796) (lf 57729259970569) (lf 57729259970569)) (lf 16175161517) (lf 3277173)) (node (node (lf 8781442908838841073806) (lf 1130534361507938372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 130857453863016) (lf 132506252353737) (lf 132506252353737)) (lf 16309182643) (lf 136351522422836))) (node (node (node (lf 7305658333200028598407) (lf 9372062987713613070400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 136901614297269) (lf 7231790286609372577804) (lf 136901614297269) (lf 136901614297269)) (lf 1810525) (lf 1024123)) (node (node (lf 963870385950048390) (lf 1130534357884059662) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575609) (lf 6494001593950499291158) (lf 12953575609) (lf 12953575609)) (lf 7047274535) (lf 3424565)) (node (node (lf 12416589989) (lf 891803996086911014) (lf 12416589989) (lf 12416589989)) (node (lf 936859236700815496) (lf 107763951239216) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080992568731861164) (lf 3539327)) (node (node (lf 16174686383) (lf 13288824902) (lf 16174686383) (lf 16174686383)) (lf 5704818709) (lf 139104933028053) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 7822338307344378200092) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 15973179502) (lf 101716973740197) (lf 101716973740197)) (lf 135804116164807) (lf 69826975162423)) (node (node (lf 112711552835723) (lf 1098963530357309448) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056383) (lf 6051207674188580175886) (lf 2056383) (lf 2056383)) (lf 1826911) (lf 1148555359906676926)) (node (node (lf 10478164998020038606868) (lf 1130534358286712852) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026937276964839556) (lf 134150485868566) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13282160193960349040712) (lf 3227975)) (node (node (lf 11745452171) (lf 1130517867491098672) (lf 11745452171) (lf 11745452171)) (node (lf 13758980293) (lf 9003056044246666379320) (lf 13758980293) (lf 13758980293)) (lf 1080995317913796782) (lf 1835104))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (node (lf 65424633159703) (lf 8781325793804024987656) (lf 65424633159703) (lf 65424633159703)) (lf 6510272585) (lf 140204310192311)) (node (node (lf 95667109314694) (lf 936833944040112140) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107757) (lf 130851414065166) (lf 8389107757) (lf 8389107757)) (lf 942183) (lf 3293453)) (node (node (lf 12148121765) (lf 1044920335768289302) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 9076626836764408348708) (lf 40136939708425) (lf 40136939708425)) (lf 16175145161) (lf 3260771)) (node (node (lf 25841409253391) (lf 1130531062167699512) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223437) (lf 130855037943876) (lf 6510223437) (lf 6510223437)) (lf 132507191877809) (lf 100067235512366))) (node (node (node (lf 4764917767) (lf 9371846805035894243374) (lf 4764917767) (lf 4764917767)) (node (lf 1515577) (lf 7305793433487435923464) (lf 1515577) (lf 1515577)) (lf 2056413) (lf 8121131065)) (node (node (lf 117110136348821) (lf 792718756098211854) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 108861583835156) (lf 8523341879) (lf 8523341879)) (lf 16443580645) (lf 3211559)) (node (node (lf 15503515783) (lf 1130512369127571492) (lf 15503515783) (lf 15503515783)) (node (lf 7047028745) (lf 96768163708966) (lf 7047028745) (lf 7047028745)) (lf 16980517093) (lf 3187075)) (node (node (lf 1450033) (lf 1130538759554515012) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 135256305746036) (lf 14430150867) (lf 14430150867)) (lf 68727597867093) (lf 116560447045686))) (node (node (node (lf 13490004101) (lf 9298122893429356281928) (lf 13490004101) (lf 13490004101)) (node (lf 12953526453) (lf 8559964867118130970636) (lf 12953526453) (lf 12953526453)) (lf 6241820749) (lf 2072827)) (node (node (lf 3825393685) (lf 1130538755930636302) (lf 3825393685) (lf 3825393685)) (node (lf 1613893) (lf 8560081966206000955414) (lf 1613893) (lf 1613893)) (lf 7986798631) (lf 3391803)) (node (node (lf 15637880997) (lf 1044926383417786406) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249731208) (lf 108863462883376) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1957999) (lf 98966515908636)) (node (node (lf 132504104607917) (lf 1130534362313244752) (lf 132504104607917) (lf 132504104607917)) (lf 117112149942421) (lf 136905641074869) (lf 138552156323916)))) (node (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 16846323828) (lf 134702591025317) (lf 134702591025317)) (lf 122609976533143) (lf 136905775538391)) (node (node (lf 112711552966797) (lf 1130481581190922252) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400987) (lf 82472901722126) (lf 1400987) (lf 1400987)) (lf 8523604055) (lf 3219847)) (node (node (lf 14832345229) (lf 16845537300) (lf 14832345229) (lf 14832345229)) (node (lf 127008023060679) (lf 8781397866791225835556) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803303) (lf 3457357)) (node (node (lf 11068316686594672508940) (lf 1130534360165761072) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432077) (lf 9076897063737167347768) (lf 14027432077) (lf 14027432077)) (lf 1974385) (lf 2080894))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 90169080578056) (lf 101717107859607) (lf 101717107859607)) (lf 991319) (lf 9372063017957968232630)) (node (node (lf 12013723795) (lf 1130534357749841932) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 6789140490831622602772) (lf 12953559197) (lf 12953559197)) (lf 1990885) (lf 3391773)) (node (node (lf 15369412773) (lf 1098963531296833558) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 9002893903664964468772) (lf 7047028807) (lf 7047028807)) (lf 13355992209000575352874) (lf 3228009)) (node (node (lf 105015240155279) (lf 1130538758749208632) (lf 105015240155279) (lf 105015240155279)) (node (lf 7584096337) (lf 9076843028238220197958) (lf 7584096337) (lf 7584096337)) (lf 1085498367650955440) (lf 117659421818926))) (node (node (node (lf 11208302727) (lf 9150449850652492824628) (lf 11208302727) (lf 11208302727)) (node (lf 4362543159) (lf 7674737322161552801800) (lf 4362543159) (lf 4362543159)) (lf 2056415) (lf 136905775456441)) (node (node (lf 954862087049461892) (lf 882790748645785614) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 134150351650836) (lf 17114341567) (lf 17114341567)) (lf 1876133) (lf 3326247)) (node (node (lf 11208532105) (lf 1107975678689460260) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035271) (lf 8560181054193896308774) (lf 128107132035271) (lf 128107132035271)) (lf 16980517037) (lf 3416479)) (node (node (lf 62126769446957) (lf 1130517868967493702) (lf 62126769446957) (lf 62126769446957)) (lf 14430134419) (lf 112434676557187077582389332) (lf 109964048269376))) (node (node (node (lf 11476770955) (lf 130852286586990) (lf 11476770955) (lf 11476770955)) (node (lf 1116998273120780468) (lf 7674674273965792755724) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 6241755165) (lf 2072701)) (node (node (lf 466967) (lf 738675560972320788) (lf 466967) (lf 466967)) (node (lf 11953940565910847266820) (lf 7305739397988488773654) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638257863) (lf 3408193)) (node (node (lf 15637815433) (lf 1098969578946330662) (lf 15637815433) (lf 15637815433)) (node (lf 13758980235) (lf 130853695766576) (lf 13758980235) (lf 13758980235)) (lf 8523735147) (lf 136349911810076)) (node (node (lf 12282405043) (lf 16846028880) (lf 12282405043) (lf 12282405043)) (lf 134704470204565) (lf 134705544077493) (lf 136353804124246)))) (node (node (node (node (lf 2483134469) (lf 109962840309806) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 5534689829625983565832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999917328870719638) (lf 140204444672183)) (node (node (lf 918828892453707914) (lf 738675560435449868) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362575925) (lf 9076536752677232869390) (lf 4362575925) (lf 4362575925)) (lf 17114587351) (lf 3547567)) (node (node (lf 1835164) (lf 792718756635082774) (lf 1835164) (lf 1835164)) (node (lf 117661167575174) (lf 7231916400593078714404) (lf 117661167575174) (lf 117661167575174)) (lf 16712016103) (lf 3293521)) (node (node (lf 12684992677) (lf 16845766704) (lf 12684992677) (lf 12684992677)) (node (lf 7449747527) (lf 8560181070686570725444) (lf 7449747527) (lf 7449747527)) (lf 62129454063665) (lf 109962706092076))) (node (node (node (lf 1105927) (lf 7379481350381815316524) (lf 1105927) (lf 1105927)) (node (lf 135801968418967) (lf 7305703361494888349704) (lf 135801968418967) (lf 135801968418967)) (lf 794697) (lf 2039929)) (node (node (lf 1220629) (lf 1130538755796418572) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 90169885884436) (lf 16980091061) (lf 16980091061)) (lf 133056612319460) (lf 3522845)) (node (node (lf 1324087980348203014) (lf 10403102742) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729796874309) (lf 8781541981979301953572) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3391851)) (node (node (lf 131403384938639) (lf 1130512371275055172) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755400) (lf 9003056057440805912656) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443662547) (lf 139649654702126))) (node (node (node (lf 13355835527) (lf 9150449851752004452406) (lf 13355835527) (lf 13355835527)) (node (lf 8120705081) (lf 114358336749576) (lf 8120705081) (lf 8120705081)) (lf 1728667) (lf 136905708437688)) (node (node (lf 5838921751) (lf 936833944174329870) (lf 5838921751) (lf 5838921751)) (node (lf 1144019871287656622) (lf 7231862349700968775702) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1892455) (lf 3178801)) (node (node (lf 15637815463) (lf 1130500274633703462) (lf 15637815463) (lf 15637815463)) (node (lf 114912455598217) (lf 101166881374256) (lf 114912455598217) (lf 114912455598217)) (lf 15369609389) (lf 3539325)) (node (node (lf 11879702701) (lf 1130534361642156102) (lf 11879702701) (lf 11879702701)) (lf 5704933445) (lf 136905641320629) (lf 139650862661696))) (node (node (node (lf 1155085) (lf 738675560167014408) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 108861046964236) (lf 1564861) (lf 1564861)) (lf 16980386013) (lf 2089087)) (node (node (lf 466953) (lf 1130500273425743892) (lf 466953) (lf 466953)) (node (lf 112713432342661) (lf 101165136543766) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 3178821)) (node (node (lf 1044931881714614408) (lf 11141341222) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 7674728341350577111096) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090799) (lf 1425454)) (node (node (lf 16308953267) (lf 1108013062084804712) (lf 16308953267) (lf 16308953267)) (lf 1098995421161226388) (lf 9150688575524852891828) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p23334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33726aac0b907b5332e1fa8cca9aa7139c6924d5180c2090c65d4d4f8982192c6684d4d88f612aa6a5c407062935262738cf89a8f017c1924d45898613842cd850e8e9f1d3c3668cd29a1b16f426c8d0c9a8714ec2324d4180ca303a39ec6a90e7a143a68ac73d0d51105620a8d148d4f1a9c0ec87270dc934fe27b8d3a9a7b018c20d83229a770c9c1904c69892631a269cc2e102391ac63a786b08dbf1b7c0ec4d37815e06940ec4d35805e01c2376c7630dda09f2684c4f71a1134ce2de86329a63133429c85a70acd34be25e858e9a4300ac038440189ee0d6c19043ff87fe1134200470f80a23482359c6b30e1d34b625a858e9a57116c22a841c8dbf1b7c3664d298506070a693c02900e1349611581449a2f00d468b4d2384de0472690ccf119da32aa68fc21901a93476089811c9a3708bc66c8cfb19db33b43884d19899a00d41a98d1787360c2a684c4d11a11345620784649a27185425f4d11808e33c2687c5a71a0934361fb82190bfd32ae2778caa9a1714e42b34d0986a614ca683c01d05ed341629c858e9a07169c279858e9a03100c11480e69937169c60f470199361c0267fc01d19c533f6277822f028933ee278814499f306a40a14cf7834a02ba67ac11319e700c40514cf189da101418a4cef8c6e18e427d8c7099db1c9c36a4ceb89f618f4674c4bd0b29339e645873299cb06ac0a14ce3898e0f9417b44258c6a161c25f44238846114c2124c1d80ca3072670c3cf0841337e2de84d9097d33761f382f6996b00c40898cb499b708bc6694cd989da103418a424b8e4e1a9a124c2490512092a359c7490d65335e005800701c1335600380e299a7139c0268144902316f432a86388c07017c19042278c3a187c0724223844e0a0411140e986ba134429940e581d2003c07245fd816203422e8c5d50ba220422b6c603096e17f22b4c56d096a15a236dc7450db533462728510999f137409c4ccd848608ec0be4ccb87de1192664c0750131331e2de85fa998b16f426c85fa998702c4071473d8de61cf2660c0b101ad32fe29c856a997b01d4053463b8b7a17fa31bc637097618ea65dc50302a531be16a8c6e997311ec23e830e996f18d43198243083d32d603a809a99670424082809a99630f442e44caf80ea02a2656c18b002532ae1168144995306942c74b978c9619445cb4ca780a20c52652c6c70e8f1d043a34ca3850a0a5c0d14ca189fe12fa5abc045008e2d5a64fc5910d411f2664f87c90b9e1f1264fc5d10ba61fca64ec06b0d871b0c64dc7510d45326639b86e38e921b8a64bc50f028632562c887328e3f1c9c38f46df8e9e1b7a649c06b0e161d3c3504c918312070a647c4bf0ce6170c2324c8d803e009c5334c8b8e9e1c2a644c45108c60e72643c05500e132160e1858e8b7f19cc2df4c8389860cfc17a45bf8b7e1192640c207098a008c0964c7f89860d0c28845f58bea19f2051c0b101a5027e04f8009014531f624182fb073931ee338849f0c5e1a3263cc6710c2a1a32628c2c918a117c62f885e1097d31de157867a98eb19c416b849d0d1a13ec15c847f18e714e406d4c71893a31b2637c18903c20722636c67105ae1a3a06dc66f0cfa16f426984be81ab035400580da8d2f00e418446958022003c0544005800a1a5c34a4c6b8a7e0dea633c06318cd31a625286870ec21ca2633c41b1825319616e869098c713441834c618b3613842894c5f898a04aa1f9c2db0d150fb61f683f308c9317607180110151316e0928481023930ae0008c2a98b307fc14e4c5786ae315627b832298a707dc1234c4f989e029a628c2a505c9313e00880e2989b1d3c3994c4b8162039a348c6710d211bae3a086ea989300ec0094c47879e1192622c3531861310e26a8399061d310647388e508c930fe61b8734987b137401d830a8e0f1c9c3834c3b81c230e600880a6986f1d443614c35840a09da619c357186313dc1904c2f81660a72616c0b10d9700dc10d80d68d331a64365407d821201f2615c4c30a222ffc17b47218e821c82614c07b0151309e27e8505038930960988012984702a4610c01101c1307e29c858a983b14141904c1b816e038260cc0b101c1305e06680cb0025305624183fa982714041924c118e561292607c505064930362828152981711f41e0839c8d5b1d2435647198ec61c62604c5bd0bf1301e23e839c980b1d44380472b8eaa1caa601c1e505d91d3638387270d911b9e298836e8d731b9c3a686b8980309d429886628d1719c43454bff8e021d4439a4bfd821202a25fdc5d1055619e25fcc5390ac91d66373874d0eb12fde0c481c497eb13d42994bf3896618d25f8c4bb097a162a5f7c4b3096a162a5f6c69d0eb91d0e27d86348d371a6c3a14beb8cd212642b8868097d30aa45f44bd18cd215c45e84bd797ae1f9a396c6670e592fa633384790ba219e25f3cbd505c52f9637b86b78eae1ada5f1c12f0576068a5f0c0bf0b960ff25efc4fd17bb018c1904bdb83ee062415d829c97b3040c23c810e97af075c3cf4bd58eaa1bda396c4790cf11bee26c830c8b271b042c8c74f0d9902b62c884b90b2502ae055800d01591a7e34f86fa8d271a4c39684b08dbb1d1436e4bd3879e0ff23aac7570ea91d863b1876097a30b2c24c86870deb0b9435ec7610ec61bd234ec69d0d791e9e3d380850fd9) (q (ReplayFast.packedGroup 6 0x366601d830c8e7b1cf40354d95871211926c9c37d05e90e561a883949afb0854068446f89a20d741ca4449807235f21cac03507290f3617b82f508de0f341c28717089133962758ce49993044c6644d8b80ca31126bfc4eb0e7d355e1048d569aeb018c6184d6b86fa356e26582f4997b13dc65e4d2589d6005c6924d57899204b26a9c4cb1ae9353e1938b269a97016c0534d25836601ac64f8142997b0d5c3014c9986a60c2a64ac59f0666143a61dc2f517fe143a607c01f032a04aa5a5c04d1a492d0e013832d025a30fc6684b4183b232642894b3f8896108259cccf9192a31fa59bcc370e6a143a597c05506c201c2596c027098a2cb417b86ff180a164439a814303a6143a596c343164d2cae089811e965300b40384b27899604ac3a682f6880301642004b2380b230c2590c01101ad2c7e1ac8070956b06e465e4ab389ce2ad2118c6e904611fe60128ab28fef13c4028859119ee050a214c7f70ff210a43f84ae3837e13fc0a94aa1880e2b8a3a7cd5b18ed013e0278d4a8a7b176c25f419b8e9e2a8203bc19b0a7a01da58dc2d305d91d3e3a783a1168d2c6612b81da8e9f1d3c02b8b471632015c27f832516892c666078b3e962f08dc0724b1587ee0c3a570c4b90ac52b7e2a0807780ee064256ec2b7056617f256dcd7f15c12af627d8c3a957717bc1fc4ab987f2035a55bc11d18b60462559c3e705e52a7e251811e953b128c0924a9b80aa330a54cc4fd06492a3e0268d52951b08641fc474f96521d3c1ad8abb15411d3e3a78b4a902311ec1fd474f95422d1c5948ab302fa2a34547874f16522d1c322864b06ca2a6c1d08b411a1a03c455c474f864e0d5458e84e70c8a192c55e874f1a9216443998ab68e9f139c58f8b23164232dc28088110e6608a43a74a8f864e2a8454c8b1c951b2a845a38b29156605f45468a8f1b162d1c32280e5199a2a6e1d08b42951f01b4193835515b62a6c54786450c962a7c6b58a9c95b72b6c322864b163635ac58c4ab59a92167c6ab4a9b89ce0124322864b1536130c55e850f0e6a1ccc60285910de635240a28ab51a9e2b7255ec59f16492a6e56f8b391ad62cda546c17d064e2a345508a9907422c5254ccb1316492a36036806f064e0d5455e8a8f15322a6c27384c31aba2a340588c4b045209946ac80d707ba30aa55ecb1716262af458f4b139a92167c2c88514957b139c02484c318fe35746ac8733045216446a48add18962ad2559cab302e603dc5984ab395422b945598abb9b262d1a55bccb716752ace0b98b2900da0c9c1aa8ab3162601246618b2b09ce2c9c55b8b2f0de6357428086ff0c7e192c2c88b2d028a16f4114863895672acc07e8cc315752ace55e80fd15652af602480fd1676130c55e8d94962f0e8c19284fd162d2af63ab822901ce02c46338abc9567330c5594d978a72337a6cac4c30ca235626c9c3a116891936260864d0a2131de0108c769b230b4c17682810489363e26382f69b1b037c18a4d8b87422b82594cb290f0d35e62618762967b00bc599c4d106152ca65a38b29169205e459e4b29968e35cc5998d7901ee2ca2599cb331b1300bc6c3c05900e12b8e2028ae2965f2c9c55b8b2b165e3572699c4f50ca634ca6c2c4ad05e9360e1fd845b073936061f387e29aff101c2048b42966b1c743814b339666016462a8b3497a3075c5e845158e66144e28a84ad0a25142e399850a967f0e8c1d08b3e9afb0fdc37d4b4980b20c7a597cb49165e19145954d7b80b23152594c331165135e61988ae09aef0ddc03e494f929a253c2324d7586fe0bd26b9c055190e002c0714d5b97fe32da6abcc95196d2cd61a4833d1669353e1148c4a9a9301246a44d1b89ce050a38fc71f0e7532de261850e992f33b467d4c7786fe320a63ac6650b7a198a627c4d506152d263248651169130ee5f8863296670cf41988b32984708a40724b3d86920cc459e43238a0a0c8a212c4fb08492fee2818cb68ec7139c64b475789ce356a3a8c05b18751d2e02d8c4e8e93016c6114745866e353a3a0c0411a911cfe0228cf88e63014468d472f8cce31da2fac66f0be91c9e63a8c70821f040c087411182060442086c10302191a0e33486828d0b19a434246818cd21a0237ec66717f519e633386788cf7199c33d46878cd21a1a379c3431aad1afe37e86be8d531bcc35447118e4e1c42357c7270d5d1c5e3a287168a6f1d5c29b46ef8eae1bba38ac7570e291bc63b186f08e4b1d043a5471d8e921c72355c7510d5514de39f853689631cc425847238e5e12c2224c72508911bc6391844884fb1bc413e46ef8dde09f267dc05119f5344619c8d10996319cc6584c8d8046323205ec1070179172633985c88d1319c4344468d8ce21a32347c6710d1d046608281188cfb19bc33e472d85621cb269ec5011a7931ee16d8c7a981b01946064395872a0c2a6b8c3cf083935be2cb858a9abb0d0c6ae4d6d8b7a18f26b5c501047620426acc4e71ab205126b4c0590641355e0128d569acf03446b2c0110131358e02c8d1789fa0c82680c5390ac5313612080e08d9b13943668c4d19a12f6e26a8d168e170b645ed46d78de61b5a366c6cd0e16051468083149ac300ac6434d5f80a601c264bc1ab0b36325a6aec02518fe2ffc6ab4d5b8c8e32ac6accc950a21317602a8c5c9a1b19546864d578986) (ReplayFast.packedGroup 6 0x1ac3508bfd1b3d2cde29c85a9166e38d40208e6111c138d626b8d0b06fa23044e1806b0d46301417a84c713fa384c3fc890a9c2700dc71a4d9f8b221cfc4704c3f811230fc5014c93808e324c6884d1f82b22cda61fc285052e068c0ac85a90a7230e62798b37852e0a347214ae38212041c62483271a2e22444e8c9d1065e279a044c089069e2242507c34713a1281e724881e936b005c6cd806b11b601140df8966918313544604959834a391a4a4cbfd119124de4de887d129509f61d0827c923312f42b5487d808e367a06cc0510ec5022606c889110fa02244e8427d97fa235a044c99d052e041c1428105021231240d18089113e131400d827d0e6a30dc096820501ea03ec44d8899111f00e42fe427d8212041c624889f098a144c6308cd10b3e22d445588af06a2345a044c4d5111e09f4044488f8212041c62484d5111e092c39d851318c2167c4a98b4711830e4c685488f802e041c03580ff01ea01144a489191caa251213ec4c51b4630fc73c4089802e06546d186dd166e1b143648c370006011c02286ad04961cd4044851306fa165c2b3827d0a72277243ec99d020e0424328864b0c8a2744624888f10fa22e44da89550dba2cdc0228041140e25dc474823915c5223e45e89570dba2cdc0228041141625ec73088ec90fb04240838c491182256436e8b37008a283a06cc891133a03643228651003a223c43e86ff180a322c39a8d45126e286413e89e7086e220a50cc04500d524de4ce80d90ca2223c43e8c050e6a351432284e509ce09f44f3488f8c8a1a8c1258c050e76351444784e71431223e125873b1a8a1a842c886a3180a28643a08045028606947294883808e0c5206cc0d90d46092c602873b1d0231fa06cc0d91d06130c43e8c050e6a351463f8e7919a2139c4dc827d115627744f189671b3608e461c88da84fb0424441897b141622f413e8d9b11d9220e63380f5127d21f600e84c305de042437982f719c60f7443e88a51b3602a4469487d80d621f4022810512ee347c47c487d81ea041c084815510fa00f4009487d820a384c06a8219126d0366741887911060364273888102aa21fc6d186c90e0e3a0206cc0210986041c08285111aba1cd443e8c05186e0bdc6718dbf07ba223c43f8219006e0362741c0ff11213a0627384e309c2224450cccff142b285450c8a0f89a616f4507897f1cff14e46504e7d85da0472546c107020a114422f80d3151a034273dc4d51ce939e627186450a2139de26184c5130a00ec4a34e7587260c2a739c5e70cf939c60838109002539be33e85689cdb179c1fe4e6b8b5a0f22734c0730111399e5fe88e09ccb236c13e89669cc70ce41a589d48e031c040354e61821209f272fcbfd0391397649289a11cb708dc66b4e59920a03e44d24e57820e03e407689491232395611b80e09ca7042405788f09ca301146724e4f81fe2292726c1ad03b1392e0578c409c9339240d681a912e53926231845908a2117c46581ab1881391e08480ae9c7f0e8471f4e45993e01aa721c58f1c832ff40e14e3f97fa22522fac485057e17d22a8c085022115162a28551097d38f626a84d307f138ee2468e2d0bb6375a71cc6750a7e119271bc3cf07f538d610d8e269baf153c2a184be8be7178c2f984be859f0b3c6eb4e3388b611542104d0b8b52342a718c4870bce38b2717c53b06f538b6162867c9c5731ac2324e29897a1802713c4db0271389616e8e238c3a072e24f868c838f072c14581c69c3f161470f4e21893a387e16e868e8d7b1af43424e1d87ae02f270dc44d084138660e98187010a065a70bcd3d0646091a36cc67d09a61b642b34e1588ea19ea709c23700c23062708c5c501651a0e2b986829baf124c6eb4e0f830e074c0cb472f88ea1cba706c5d51be5382e2968184870b0dc41c24e098bd219f2703c4d31a153816093817e9c07154c2a384be9c030b2c3424def893237ba6ffc2ab0baa19e26fec12f03f208726fdc5730d0d37e626a830c97ab2f5433d4df7858637d623f867c87030dc41c04df385561d663ac86789be313641854def8ae21a1a6f6c2b108f219ea2d2c69b0b4937ae1e7841e87530dc41d44de980ba004a6f3c2190ad937960318c189bc7140418e4de18af61a1a6efc0c3021d1d663ac820c9bbb1d943aa86fc9bb711c42e786789bb312641678dd78c121a126eac3851ba71c5c35d4dd18a0235a26e7c37b08c9373639780851b971d6c38b83849b93068c0c685629b8f00e46274dc589a617ec25e85629b87051c0e14dc180c60c7a6dfc4cb181d35ee1ad8d7a9b7b02c46244dbb89e2050a6dccc9d181d02ce05982028a83150414e4db78c7e144a61cc05d15c503ae02d8c3901d536d602d80e29b67037c67d46dd803632746d1427d837e02ba0dac4e7008a346c0a281f5059a06d436e827c9b63139c262859f0a1d36be24e868c9b5b017c68b4d8f87d6363a376c4e70ca231fa36cc4bd0bfd06c603980a4835f131400d84e700821a8c3508c370b22317c09687411a3605140fa82a7035e06c437686d9032d34be25d8d2e9b3313746cc4dab8daa0c9c125806a9b530a746d3c5c10405369620b83249b4713146074da189ba00ec1874c6b80f231aa6cfc4e50676006c39ec4c50e7915062a081909b3b02d41ed4b37898a13842cd8b37181d366e00b804100d5))) (q (ReplayFast.packedGroup 6 0x4242ce8e4d03b233dc46d41278242049c1cece3f11550bce1cf88b4824f2674044803d024200142318297050a114400b8851024e20fc0d182f3073a26f469882ff873e2712179c2f310a20a1414b812703461e84083810900260a1414b812703460bfc3cf48518242118c22c845108be2144440894e90a30bcc00b899d007a0224090800508c6041c228810918920e7443f815912ce011403586a30d421aac2c88e6919ca214243fc04708c600f42288109020e31241ce82f3002e26740448121000a01ac1cf86a30d5639a4428c159020e04244068c251a612036231829708b20a34228845f0212071472542f3901a1a842c8899d032a00f40448121000a0bcc428887f11030e844a4487f873e064c231810708b2114422f810918920e7469883a110f32ff46204851832a064c231810708a204244a68c49073a34c44ee8ce5109705644b342f3933a00f4044812105e60012406c99d032a00f40448121000a074c179c047008a259c0ac894c83a7005c035408192a605bc4d8400588c6041c0828451021222cc44589eb13b2005c19a804703a6212c0ca895118920e741b489c3101a0204009803712160014060c6a300d50016602800501820bca425c8b3111627ac4ec81d3008e0cd400b806b0d461aac7348e6683a7011c19a8017020e04241bf89c3189225440ca806b0d4a1b8c1d083b11a6e2382090c0890242222c0e98109020e004c01c89b483a72674044803d0242222c0e989c30212041c0098015116627ac41f8951006e242c0aa80f9135920fe1a089588ff3176c2e4412183a6058c09047d7868a0d2c4e04121807a0a1414682ed08a21164255810502411e9607f89a0885303fc48041d3885234fc01e842908c6041c22881090fae074c624839d0f49074e21487d70b4e14e44ce803d099a118c14b828508a2068c0e9839d0acd1f5e3eb8881007a222443c8429133a0a5c0838285051a04240e2888d035616743fc8c4906a6068c43f8195107d1fe6444887908c611441ce888506fe212c29788508faf267401e842908c611443eb88a1008a2d5c3fc839d0eda01ac350859119ca1e9445a47f996ae1f5c4508045133a10a4083810918920d4c3fc842b116a2f5e0358c9f19c92d5e3eb803d069622ba3ebc4291a7e1f5a3fcc285052e04240838c49034610a44ce828d0b4e36b468481c302f609d405347a5899a0a5c083828502121e923ebc99d007a10a42668463052e041c142845102121f5c1ce87f90f4b14e42d387a50acd2cde2ed867c8ff3005c08381090fb6004c01b8b37008a01ac35186a1180a164467289ed138a24341bf87f8966f1f6c0848107002600dc571c0fb11f11f6e00b87db12d6258c4a289599b7e1d346a947db802e011403586a30d4230dc2c88ce512a636fc4e247d7988a10a20e9c3530b4e34240bd827503a510a601e8089133a041c08488b3111627ac4b787d7008a005c1bf834100d61a8c3508c050b220bd4256873f02862564470403d81122674214803d116627e444587db15c62cdc4b7804519ca1b3c61b8e71007200dc4e18dbf12a12cde08381090a0a004c01c8037138625446df86c90496399c69d8d9a95c7022401e888b136b03ec48547db811200f42148297051a276472f87da91e3041c08280371af9230672d892e8fb7022401e842913f204241d280af11c11f5e4e18c4902fd1ee64b989670f630e94465403d852e04240838285007a1e9661281a28f3b0714723476d802e0074453403d88520a5c1468e5f0079074e5eb87d6807b10a44608891007a074c4ce8e470eda1e94724879c8f4b0a14146816305d91e763d98c3113a11db62d880a71339074e4608463181617a2053c0a70eda1e740e987da8edb07440ea87a48bd3041408f403d8b620a142288569007a19f2053c7b90f32075c3d8403d821202a401e835708520a3422c85b10d1e042408384cd0ace004c25c84bd1182114422f8531014e18d46998bfb083e08ec0bd8037026a38dc2ff40a7807a0d5c22f8459083a14c4214899d052e0a340e4868f020a029c0b18e490f6e1eec3df87990eda1ed430380851179029e1428105051a39f201ec5b10ad2042408384cd0ace004c00a84b91182041429986530bd2179c053815901aa00f2053c8c1112210a44ce8297051a04240e280a711e2282c4b988e509de26d2478c97f09d623c44dac0410e7e1b541258c3313a201aa460c5b1099a114422f839306ba371c18385670ad212e473680e8913f099c110487b8b26050a362c6590cf910a64ce85390b5230fc4608ae3099a342c1be8c3902b210a443c887f110a06546df801f0d8a1ab47348e6110f510a629c85a91872056461988c108562744214442b8036005c44f44298212133468585390b5230e4054815906fa23044ce89b5008e10a44a588a7032a01ac46b86a30d5639a2214c9b5008e1334685837d1182118c59b8c0b0a6201ac35186a1180a322c17a82f3095a0f744418403085610a259bc5390b5213342b284f3050a1144299867d0a7a15924dac4cd1a160df429c85a9186613cc46089bd115626d438482f50996347c4a649b58d5226d46cd8e4711b52b8e61f88c101122674459888b1386005c57189511b7e132c364824b166e36e46cd804511c239844b74b37864e0cbc68b89d895c7222c5718b3709be13f427f8b5712de) (q (ReplayFast.packedGroup 6 0x259c4b9859b10fa25140d0803301420e5c1cf896a807b000c01f812300ce017402d812118721b6401e88a112ce246c00b84e5129a01aa01ec00300ce0174090812318721b6402d803d0eda005c00c88a31156226c45e88b51132036407984c1114a343445c403d8006016c01f806b0d42164468d8731035600f2398c00300b620fa36cc003007e2644459896f13f2005c5eb4121824630e40338a150a72000c02d805d024600fc39881211156259c494801700d61a842c88d1b19b6069450389e28243000c01f812300ce017402d8539142a1cc436c801700d61a842c88c8b125e246c0908d1a925f1394027473193b222cc4b7892f002e13c4398806b13fe1a844ac8a06942b048c2d489e706721e1c091806906d922f6459889b114222f419d87308d4f16446458d8d19f5019e091806713cd02be06d8459051a1a32033c0af0246000c01f800714060cec272806700c21a9c00b806b0d42092c645873b142a013c4624a15800601841d2893f007e336409d84e5142a05544dc4a158c9a2852353c4e50676225444d86a7129b1a84645804e8d4f226c35388af81e62292033c4e50676000c01f8297051a070c0338017114622544508741074a0e8436a88b5115e1c4429c85a9062a281c20288bc80cf01a4001806709ca0cec01f806b0d42164464583150806253454688ca929b0cec2728003007e01ac3508c8b062a100c2c8828d052e070c0348067129a2574546cc2319f525361d08459051a35243dc896b0a7216a4546494989860bd236ec4f10e7d053e0a4858e815f048c001803f052e0a342158c3900d61a8c61b814f015e05240e1414f93b2262413e8c5f129902be001806902fe053c01f8123187230fc057894910fa239436e859b116902be29c858f0b2e16a443e80af168d30fe001806902fe053c030803f0856048c61c806b0d42322c3518c371322254445988e1125e36fc6dc83a519b2270c26489f913fe365c4fe4c3986720d3c4ec494991920e944a948e59312233c1d289948247000c0348065024605fa3b5c3511cf513ae2758ce5028606cc4674123851a000c02f829700ca070c031803f000e01a40c18123110a23a43b58995130a2574467899111460d1c692476b8ed6252447288e1119635e446b49498d4e1a8412585910e7623c43a08d7f13f123c64b789731a8a258a474c3511849221629c84fd0b52163a3b5c327184a1dac1a3892511e203b4481412380d2000c0328183051a017c14b81c300c62674091834f0ed724bc47880ed1215048e02f8065007e048c45988e102522522091c007007e019402f81dd024639243bf41dd91be22bc4b586a700e606a444241238a72135c27e84bf00be018c032803f0b3e048c46588c5112a139c00b806b0d42092c2c8873b19b6143c47684c10b7a23a2091c59f007e001c35386a50dc6135c00381050ed6041422c845103ba0b8425581228d4f01ac6cd86a69823304433d4c25872630f2355c96b0352237a043c6ab010d302e1cb8cb296af0a1422885690ace134c33e4a8d815a1a34503c4fb0b1d26d601580d292b306942c881429293366c0398885910a1a823e1c79b010a1f0a46dc1070212019400948a78996009c446cc9d025506e60dc80aa910b1ac40524881869a139c39e47b583521ed243fc05f1c8d21464c689ed19ca25aa41fc0f51265207e3cf83a30f4f0e844ee47a3874622d23d0c7a70eed1e7e231845908a2117c46f8c41073e236a3cec10502391b7e0d586df19c91dae0c98d2302711b6607a889a8d4f041c0828019085635f444c4121834a02aa01ec0f5123d000e0908003007a0e740378463052e0a14082828d08a2117c08e811f078e302c176816d151a09d413781a307f61b6201ec003052e0a1401e81a3026201c201ec00316521a9c0018121073a2674083810508be04243ce803d0ed6004c0158c15120603143d1479d8f3a00844ce800302420e74353879f0f42132c1be8dbf0d921c1c21d82f88f43118c22c845108be0d0c19589511866253a3cfc10708be0424009879f005600f40ca8c151b0223da3cec00302420e74453878706860cac4598c3311551a9e0908285052e000c353802d03461e74685899d020e0414146811d05da05e40b08269038a03847238e490f42207a36cc6d90ad11e860018121073a1b9422c845f0f4214042108b488f3b000c090899d052e0a14082828d0f3a16a441f811d05da05845fe81c5140d20fe26684b30f430484001839d06421b923cec4d3050a0a5c00186a7005a068c2288e6e8dcb1e741a186e48f3b26f419b89c28dcb0cac4ec46a780e2000a1cec4d5005e0d7c73a42ff85fe26f201ec03d114d0bce1aa8dac84fb118c22c845108be22ac0ca894e825323840d4896e824f14e4681412188b2041422884ab023d02be1d088c881130a5c146879c807b06544a54003807a27d40938121000600141bf839c800b09f44de4003824e224441f83b1075a267401e837d011204840028463052e041c142845908a2117c0848c49034634c417980af129e27740ca87a10dc21b943558c37049604a40358003010e004c0618039120902be231845908a2117c0848047073e0e844a98c41032a02bc03581a50d4d0bce17988aa907f041c084842b18921db2093c12711211b1614284510a661b140bd4127807a048473181268f43) (ReplayFast.packedGroup 6 0xf4083810903b62544019801283b700f40da806712de011408089c3003a01ac3518c37180a132c0d782f7025a00c4063890a836b019c01e81b511b600c448580f903b626b402188c083b7019c01e8101138606d446d803312a2132c018890b00ca007403586a3180a30dc31d82f6836b041408489d9036a25440d08033013106d60238101138606bc018890b0996011c00e806b0d46301466e41af8202270c265801d020a042403588a70d46064c6028d930141040601a80c1873632ca033c03d00d204140848067020206bc00a801d0036006446d88a10182028421481a1168d06be0808067007a06bc0da81db079a236c01a803105ff03ec48141db807a019c0d781db11b600d40188033130a27142cd849483b700f40338101035e06d4083810905fe31242148b4713da26344b584c503b50bfe4b18bfd008a0bfc035442989aa0e5217fc9851c920bfa0dac8a1000e32ca0d7c10100ce00f40da81af000e00fc02f8c0b131a19ac4b541af836a040403381af079b0f344b5804508520f345fe866b91be39143a043cd852e0a341e64429852e0a344c683cd9c8222120d7c1b509860bbc080803d00d206bc4c68c0b006605fa0d7cbfd1c9206bc020806b05ff1a8412585910e76346c47841af919606bc0edc0450ec506d601e806711b600cc01880650986040421480fb11fa23dc4848d45072e243429c8e610b52230c02088a703262d5a0d7c46308b2114422f8878820300f417f83cd000e00d40188033020206bc2cf81b51cc2125426184291a8a32dc2898953121a138c31f80f9141626c411c8cbb034a1bcc38187090dc61a640ed812d05c230d2214c0070e6a1cec6028c3704960bdc03580430c7623d472d84288c7719ac72b44959296240c26289c509c2143c39a8c37190203b472e41b58b3e00d40198031092a252c48188d7098a010403586a3049630dc39d812d0a1e082c27184e1139227340da89c4892b167c0198031092a1c2460286a90e6a01ac65b80410086138c46288ed0486335a24ac4c30b3e0bdc24a8735087a144a24ac4c305ee30dc24a873b049601ac02088c90cd6230a24acc3709860bdc1ee8cb70a26138c31f849511ee244c09682050ba62444269863a892b32dc2718d45186e130c17b8d8f0cd6254c4ab8955036b14e42de84d3194106be01e82ff079a001c01a80330062251c4c28e7711fa32bc467804100d61a8c6028c370cd60bda080c03d079a00c417f810100d601145714101807a0f340198031006a0bfc033807f04961cec24a81af008a04020d7c24b0e761a8c602895d12c623c447c859f0a7213f46c78cb712ee138c269897b0b7a12fa080c4c50d4630dc0968c5f054e092c39d86a10b2204046d888811a3621d42cc8187035e06d224ac94b128e2514261859f09ce143a1e6c2ff00ce00f4083810911b60f341be839b092a1b6403586a30d4230142c887311906258c3a0801300be203236cc107021200fc009449580ce236c0348e04879b32cc01e42ff80ce00f403481050212005400e801b0032125446d859f018213541cd830f0142064c0d088f7128a0fdc4aa864b16262d0440681a510fd03064a5890309ae068409c82150305019e01e8069020a042403385390db2030400a801d0036228c1d5859f05fe0e6c43b42ff820a042405081a11132252a060c105021203041e6809b1816026441f819303421c2417f8b46907f0df44a488a0879b03041e686a300d600fc41f43cd8b3e01fc231810508b2114422f8109180a30dc452887d19060df405081930342317c1e6894e914b0eac034889986da2f6a43ec105021221de49b873d83420262060c007006a00cc43b873d06fa03046028949137a22844a5859f10f921de0198035000e01fc231845908a2117c0c980c1180a30dc62f894f079a252a060c0c1107f042402380450082399239ec105013d19ae063812c879b130c080804709ca01ac350824b19161cec18a83cd0cd619b434946d9820a04244c4804709ca125403586a30496301461b873b0db21cc40508e770a1e165c5ab473186fa0e5c1cd898d1906261236cc1930342317c4a34495820a042436c42ff8d32317a033c03d020e04140338731113212544ee84e10b360bfc6a284c30e6a1cec602824b05ee01ac1ee803f008624a40708237134a03e4679890485ff041c08489bd006a004c17f803f0e79125603f8101020a042402384e500d61a8c350824b180a30dc645873b062a229443b88b3079a271441f839b18be064c05043cd892a13942618c95079a0bd2459c877092a139403f8101006a00cc4e289530986356c64a83cd86e20f32452c59b073e35144518035006624da451ccb311430e5c1cd89c09133041c0848015003a006c41f82ff074a37a440642ff88c6041422c845108be04244a782ff137920fe0828109138a0bfc4a9480d820a042446b82ff11911cc6033873111c91b6600a86d88e6301745fe4067852e0a340e28067131226541d280ab119d1b6600e801b130a251c17fc39b024706840504121800e2ff2033c067008a0a5c14681c5007a01fc080812110ee048c0038015006601ac4a981af1019048e605812113ba118c22c845108be27b41d080ab1881048602281050212166c67287630dbe1b542618193049601ac00a80a1072e0e6c17f89c080cf00f4082810912ba)))) (q (q (ReplayFast.packedGroup 6 0x14c060805c81e7001c0148002815f26f44e083a111ad0226013808881431aac4c6408189e201442c88ca90285019e14b82850f3205c40d1405d80ba118c22c845108be27b44ee83a11881017614b828d038a017201fc027099604aa01ec989132a014c1d288ce802b041408480990ab2026a002c03d002a001401f89d100ce398a02ec0ab103e1e7c1d289d4807f0014193899d002a00f414b8459051a117c27b88db007e000c031805f0386048c724805d063a020421080a1069627b2050c28d052e070c14980a1048a1ebc05783a3125a08ac4d440af918a08ac46940a18cae110c3dd408192d6232c1d1897280bb00f40028015007e000c0318067099a13dc19385b10a66116422f805d0cae108418e405d868a1e9201fc005064e2f6c3eb8015181500164ce8015007a0a5c083828d02120284040800511b632f40e18885002600fc6058e4900d61a842c886b100ba13ac4bf405d88c61164228845f116a06c46204005807a0054050808100ce16c4002899d099a26f46058003007e01ac35186a1180a1644079805d12ce33944ee853909e6162c2c780af034a158c1e6814281e71164002845108c6117c01e80150142019c4de8c0b115626740408003007e01ac3518c371b7e253c3508591029e2774275884a8143001405089e681830a5c1468c848143005408481070026030401e8d19002a236c4ce8297020a0a34084803f00c6017c0e181231c9203e40d0816f01420df4079801d00d61a8c3508c050b220bd4256814312fd03ce49280f31341048e27b8d0e81f3048c07c89c110a200747224123820a04244a989c50036229c03581930d4602846028d6a81f30414084859d01f2064c050837d0246339436a824b00d60e8c00e88d6824725144b1801b0e02356a07cc6df128a229c4b140c1800a267400a803d099a000c07c80c103b6236c02f8c990246328c69887db0f4622520edc015133a001400180f9018200fc01e84cd1156005c03586a10b220bfc02e896719ca277429c85a709e6076a17fc14f103d048e00a899d000a000c07c80c1007a133414b828d11b6018c02f8c99038605bc09188af1135048e091896303bb0dfc3c4412383ba03cc4928123118907764d088d302470dfc3da40f9807e275446d806300be24b40ee80f3135103066448003133a005401e84cd052e0a3409180c109ee236c02f81c30f66392429c85a70b1a12fc07c8d088183000c01f8005133a00f445581af002e01ac35085910181048e6448005007a0d4c4f340c1807e2774672896700ba207a002c03d000a005c060842b02de393a060c015000a006c00e81230182252a0edc58b015e158a091c01502030414084873c8103006c00e81050212019c3b6894b072e048a002c0150102302c00280810622267408081b50f3e207c1d289ec836b01746574101852e0a340e280ab06221e7c40f810112d50016040803d099a14e42d384f3036a158c2b28397032606840ed839b072e13cc2d385390b1e069417f814900090bfe1cd804700d6229c35089630b2236ea0edc047168e01ac35085910742163c46481a5037e36ec4a241b5810200540da4005808e0c444538005138106d608281090136158404c40af8a720a1422880ae8103000c01e8081029e017427985390b4e011c03586a10b22163c0d28dbb12fd053e27985390b4e0a5c1468c8509e6169c29c814f00050206023806b0d421644001899d007a076c0da806105fe12b427488b5126636e4079808085ff011c03586a119160c5417f840712650bfe1d284071189076e023806b0d42322c2c8800300ba016c0ed831505fe3394203891a85ff011c03586a11916000c02e81db062a016c2c889731b6624ca0edc4e909e225ca0dac3110f7239246dd41af899a14e42d384f3097e14cc2c580f988b20a3463c408985ea1d34095406786ba39ea00ac99d000e000c018803d00ce005404481af02c639640da80f9000e000c018890d074a230a0dac9b1074a234a0d7c007195e000a044c03d002a13e40038003099a14e42d381da802b00540338007000600f42668429000e259c4b980890f6100560338007000600d401e813b008a27440d781b50112392400a86a10b2233940a184f113b9005600a806a836b16c40038003099a14e417f41af800e000c01a806713a204ec019803d099a01a40da83670a72169c27986c5035d10a629c85a705ff13cc0edc1af0a720a1422880af0b1506d609d8015000e02243cf8101808a04ec03586a10b2233943d3885080cf001c001803d00d2040409d8067008a00cc0188035002a1f5c17f80fb11ee01ac45386a30d42064c60285911ab633941be8d31121906be2b180950ac9040607d81008243031c062876e820300f40038003020200c407f816312010406003800300622b8a033c4f7000e000c01984cd020e116422f85b106ae315c299817b0cae09b40708420807b00f4033832717b6283c033803d064e2f6c1a289c280cf00f403389910202270c00e81b512de076c4ec81af09e2011403581211b3e1a820d7c067036a25bc022803d0202270c00e8069035e01ac4a886a309ae068409c8c050306085410b890b1b1e27f20edc067036a25bc022803d132204044e1801d020a04240ed800700be06bc470806b12a21a8c35081a1180a16440508cf9079b0df46c241db80ce) (q (ReplayFast.packedGroup 6 0x23da275c08509d52b8e703866a9567134c2b34a8d890a17c433e40c98ba6032250ac4d31c52158a507c4db0bf5183e26b81388a8300440fe8540826304c430749fd81de2b4a11fc23f13f9282e0048007015127fe43c8a0693fb02dc4fcc5c50405122e2698600890f0b0424540cd890e0b0404880cc93db018460d49e3857225ae169896a93bb0ae449941b383662d3a4eac0370345274630b83d50839273630b86211c0527264948d268ddf140464742a7805a321a0c3c187054e1bba106c253041927160048b209387147c33149c182ca198a4decbef1a0126c60aa81a2812b04c404a49ad85862cda4d4c2c3053922e629288b888e7068c29c84d70ac5032615480c908e5269603d837a8e63187467046b98d721cc24d0c03101a1025604a81a2933b0b5c4ac49958b8e0f5c101499183fe091a4c6c1df028e0b645fb4911859624424c4c3d90b9126163318d6d0cc925fe3398201053925ee008800b013525de008809a92e70ad44ae46d988e62fb436c496f8c4a198a4b5c26b05d924ce2428e72819303244994967856a07ac42843d187a218f24a8c17d12a2060a4b1c5bd0c69257616a81e512b309d41764957857219f2341c2db0d0514f6244867d0a92156c29e485185a609a417644eb9c1e214427549558a62060a4a9c0311acd25460168e26929f08f40e1494d83fe1774658494b9226116c63e4947899e18022f5c5eb0cc911ce15484730192043a4a2c4790192383249bc02b01a1229625985fa83d307a445249338d720832460c5eb097d08d623c82b1118208d23dac2cb1bdd161e2c387b4925f32bc02f805306d124b600380d292530034003809c8a2b164419385148dcb0c9c372492599ae01c248fccd7190d246e2b781c68c7312f425c863892270bec60a465d8a2e1972488c7b10d0d06d60e481b5038924360298cae9217135c2b249098296071a482c3cf1207120c17d83f8920312e42b247e58ce61f9247ec483188d23e61eb846491ef0a8417248f58bde23b624388ec91e3087426d822091db033c5e948e58a56198a469c1f111a5065e428819691c30b2c17248df8a56199246dc5010c69235e281863491a70b5c17648c18d7e230245ac4f311691976281865c919f2f9417148cb88e60a8c062810e9193014c02b81c291470aec0f5826f05da04bc13781eb0576228a304c2cd0c11231616a81e105d918b61588bd88bbf0f5430b85df0c5922ae03f88aa90ff0ac423c887e918703c451248c18ebe19e245ec05501c122e628d84be916b13d434847a7890e1e9a459c4f50c6922be1ed846491571a7411a48a780aa039a452c2d505d9228e144828b043a2cac5f148a1864e14423dbc18502fa015c65d469387ca2e0a307c0910345183624387b68a17183430786930a15227e163825705c5226e65285d8844b0a441124899854a19e2341c62f0d2118263048682912b13ec31e45898b123192442c4991bc121ee026887a910314c433247b18f621d9a43fc67b17da08d243ec289043921e633a818d0539122e04b848a90ef1d5433d487588f20ac40878bed0e59214636d86ba9097045c04b8e2a907f12cc69646f985fa1ee2316c1fb0b9116962d286f88917122c08c46298c5a18a2414c7b9000e00bc192836c903f04bc0bf480d8a5616da3f2c1fb05391f6e25b84b30c711f5e01a830e8f730dbc1b280590649083e107829c8f6f033c08c47b58b1212fa314c629097d1ece1e883f88f631a7c17147a78576033c04b81188f4b186431184be8aff15fc2c184be8f47139c59c479f8cd231a217fc1e705fd03e627880f88edb0ce4649474f89962d0a3a6c33f0e9d1d0619f8ab2892b17bc24a473d85a237ea1e6c48707990a5e0f1829681431304050408989920222398c2a91bbd1c0e0138b268cdb012467c45378cda14da380c2ad09d508d615882348dcb009c6ad46df80a236ea36cc4711bfd1b161a28cfe8d6300946c746ab89fa3692345c645172d06c626b81b082471364091466b891a38b231dc36116790c8e03283228aa300ec66744eb88ee1542274cc3d17b6068a0a6c14d00a605fa066c0cd023112560fb80cf113d118e23880c50562043a22fc6190c461512215c49d05b61a32214c47d078a12aa1e6c0cf073317bc1fe42ff829205f40bd85a700a6071a14bc14b0b062fda13ec2d91b8509e61528dda846b11e4088423385ba161434541db8c36344a0d8c033034204e20d7c38f073211920a7c23504f208ca095c2dd015504a60228d1a824700e458a410986c22c8a080c055189503e60278ced169503ce06f8828818314e4057c4fd0b15028627186410a210226105812c80cf001c190405d85f60dba01ec64b0a21005626183430ec50016002889101e639c4036829708b20a3422f80150006016402b805300aa070c20f803d0efe019c4c88989123e017420387e480cf0054001828d00ae0a5c02981c30efe00f402c81290f0e0176372839d0692028201ec0150006016422c845f00aa107c0d7803d02e2017201ec05900790176001805900a60a3402b82970386392403387b30f6e0c4c13e401581e6116422f8c0b02022f6c00a8e7100b2015c0298055083e066c04486e509e60172044c109020a02640c98cb306fa0224057401581e6005403840898996022200ac0f31966042408280990a9a0054605805900ae) (ReplayFast.packedGroup 6 0x163633a86710b1a25844d184e71a8a32dc4d98597015d163633a84610ce60a6c22b844f09ae1bbc25f84df09fa16344e389cf0c8e31822c6c4c31a8a14443238a0c8ae719d433886d10dae1c1c2c681a5137615cc4b28703196e13ec6b7457393d21b7c36a87110bae100c4e980510ce2130c65b85730eae165c31f8abd1435163638386710b1a268c3828cb68e0f139427389688b1b19d4338870709f616342cb8cb713a51c1e50d86710c8e144c382c59701591c0e4b4896512fa191c2b946d78cea19cc26e84bf09f61b5c4b0897d0c8e144c1ce859f12d91b5e36486510a26167c36b870f073a275a36bc39d13e51b264db86450a26167c36446d18da2269c4ef865118c11b465088c611a8a274c1cf86510d930e744d546c18b2235244ba83a512d11abe26184c113951ab66cc83c11b41164e278866d0b2600fa349c4d917f907a613881e88ae7130c1968cd0898f139c28844af8ca6331a256c291129d0fd62b9879e86c30abc5cb42f9857e11fc70441af85ae1a32084c043064e04240d782f902ca308c69e80f715d50be608483270cae30520d7c657008604240d78327182a03dc07e8b011ac22b320d7c653008614b40848327068a0cac0d78d3d0d26296c5dd8171098e0f9460880271aae1b2438382f906fa0f220d7c1090cae0c9c0d7836102e230520d7c6530212195c0d7832b068a2eec5e2891914c50d86021832b06c203dc58243618c7e010c0848657035e0f94263834506c2009c1048d5701ee1b043638b07146a16443a38cbd02ee176454b8af3095e19b21b0c32709ea35a451b41af864e0eac3498d3d067a30fa084c3f5035e0d8419881090dae05945ac410982120d2c6c58a3886c32d6c0b28d8b0dad06be1fa832700861ab436b802f035e03dc6438b06835f0fd435686d70c7614a4193802f061a120c1ee817702e212b402186530c7e0cc45dd8361168a082426486d10d821b1c2c887470bb212bc5a58b050d5e10640d78bd28d5f0cc45dd86af01fa2b3a357c327168a082426486d10dae00bc18683dd0d5d1b466078bdb14fd1abe36086c70b221d1c2ec84af16962a6c58241af864e1b5c017830d07de06bc4fa833113cd1ab602183f5064e34f407b8b070696042451a44ad8a5213d4250c6730cea12fa1fac39d07e9007e00f81951cd2128435784ad0d92303a250c66d1cd21ab436843f58a52010c19386a900720c3418583ef07ea0e2407f8893112203dc2328a35094e106411384a08daf1b5c19c834b17691b5e52f833114b51aa607f80fd14491a4e3498bb5067a2e8a34cc0f714691a4e188833118890d860848b6e80870d840218657064e1a645268339171234f4349469982122e24198839d17190d8632b80430d3229340848b8906c200bc0b28b5100a213c43548aff009e1c4c36b807102ee014c0a18b5f03522a9a354c0430cae1a64526802f165d1a6632b86930086195c34c8b8906a634f234cc657008e1aa434c8b508d53010c32b8653173214c40af815916be2cc4264801b1b722f6c53c46998086195c34c86a10b22322c32b85d7080633ec36f8229034a03ac55383a5024e2e5234cc6990e26175c2018705171a1aa438147058bae100c1d08703954e016c07d8cc315951a6627880470dae1a64553873f16be1b140b58b308d8b006c03546a988de366c53c469980b61b5c07d8cfb159602061148c188087195c5c186531732020452686c50e121aa400e8c3500d6011c0218b8915fe14c469e469381ea2bfa33bca4d01f62b2a040c657010205dc5af45d789e2329a040c657188e2e3461a865317322e0c26386930a5213d431f81711662009c67186ff0e0a1c242c887470d3214c429681650e062d440c98081172a0e7c6728b89009a34f461c40818b2214e45fc80810cee2e242eb8dad095e19b45534c47986a194c32b8693170605c42968b310e06064c0ca8a79072e15a4335809e986b195c5c184f5064e30d2622cba906562ed261fcb8301ee2c0261ccb0f15fe2b940138d56958f082c563491980b230ca35ec2cb092e1af448c46938d262e623d8c7b11c0130d61958345149a35a45c44c2396b20cac5aa4c1b893637aa593c45309550ee63f383b90fd51f861598b2705d90ef61de87e0925b003c4964c15982a03fc1a28b82982b2954526832b01ee296c69e8a3498232d141958b3a9817120408c4bfd88f62f4a5f2ce3d0ac619d46a148f783ae23da5ecc2a503ae2f5447b4bd789ee0c72087c2a9021d22161688884892b0af424a4089804602224c4c20113111aae03186aa8d9b01443664b2d89ce2cb25cbc46d18212d5e0318e1682230a8c088497f820e25fa5a1c62508392d061478464919f087c224821c90ef0a9443b4111919e0442590c4d116412cf626c830e9673124c3cb4b3780c2330a595c2df05390266006800701311f8e28284be84230e6c108443f887e1f8a593c28904fe087a591c01100160272306c2bd0c192c8601a830c92330a94470446988d611a43f441fb89a20c320fcc1f903f522be25b891883f70a540fd88ae962b1df43b487010f111fbe236846b0fdd1f5e71e856a842313543eb420f8422083a561cac30f0917e625d84b30bf120ce2208439106509e613c82a517cd2b0e3be81d10efd28ee51d80fb15851f8e21c87e28f9b09643e648c18bba2302589c70117ca))) (q (q (ReplayFast.packedGroup 6 0x50c2738045028a35241ca86c909f6141c09481a50b1a1a9c66d81d3045219c43998c8b0bae100c305861101d609cc097826f1082074443340eb8d6203ac0d888968d6306c444e46a7808a074c45f806b0032245410a81b08b1b139c339866f0ce21a841258c8b0e76175c05685970a26143c31f860b0982163450945078d9213ec27e8d490ce619bc46e89e513ae336c2cf892b0a0e092c39d80a10a26278431f858d842e283a283c05b008a074c03588ad003201d46de8906872b0114672864d1a921b2409481a509ce141c399873b0496074c1ca84fd09f6163446e89e5115a336c03a8d4b12551636364864d09ce35240228ce50a0e1ccc39d824b03a60e5427d8c8b028a08a42eb840309ce013c07d8d11127624542c688ee872b322c26e88e7116e0e5403a89df0fee013c02d89348a0f011467286c909ba19340a1816f02ce000433a84610ce60a6c22b844f0cde141c27d86ef13be0e4c2b58745103e282432a8a0e8a0f1b2428384fd0d4d141e36488e90a0d1a9e3648129034a19c428385a9015919360a1816f1409163602d8c4a8ae719cc33886330c6a100c11482f2885f1a546da42f3992e175a0a1c9bb01fe0004449413f81fe26ea09bc4e7008a1a9c39940af8cea19c4057400182ae05a40b68001064e050c09b813f1ba20bca024c0490f450bce14a828f048a0c9c01682990ce6115c338845d083e0bcc31e84dd061613ec0e28573066e262c4b4892b13be08ac2cd81ab0692212442289d7078a10bc4234573866e269a09fc137028600040b6815702e204fc22b845d084e0a541478245064e0bcc19b8d99134e25a449589e50ae608ac20480ef10ca241c1fb86608ae7191432889b685e70cdc1a189be854f166c508414382e2281209fc00100b20c9c594413d8cea19c4326413780020c9c153400182e2000409b813d13b504de00081710dae16440b689af02ae25c40b48993026e24c4645867100a213c436f8cfb0bae339433681a504521b042018ceb13f504f600081710dae16440b689af02ae25c40b48993026e24c43398671027a238c0d480490cda04fc65584df04521c1c500413d82e2055c0b4816d0002264c36b8591135e25c409b893118ce1c2209bc6750ce201345a5822b19ca137c09f858d13f5000636b859102da05a40ab8675051e19c414a82f30002091409b84e71a92050c33984570ce2117449188c700a615cc49d813d1256107c028863d19ca13ec49a457388ae1174302822d0e1e10840a0892b03562a6449a4143809a2d2c66d814319ca26cc4db81a50da104de0008157123a05b407b89608003055c0b4816d0dae0bcc2b98735180a000426f84e7026d00060ab816902da1b5c17985910ce619c400086b11a92050c0a281a504521b0437685010e0f106c31e46ed9916164467281450452050c0d28d4908c219cc22b844f0ce21174376863d09f61d4462046ed88060c543a888dc8d8308a40b686c10ea22352360c6d70b2232ac3a888ee8d6300040ab816902da1b5c1798c8b0d6225a418a84030d821bb433a8299051e19c427d87038e061652360c6c118ba2332376c15712d21b5c6458cf112f91ac60ab816d12c205a436b82f30ae61cd4602802d051e0a5409e8247026e1ac407e88fa8d630154080831700e104de0ab802d0cea19cc227845d0d9212fc4b284db026e25e435888fb01622ae209ec67508c20a6c22b844f0e0d00060ab816902da1b5c17985730e6a30142c8867508c219cc14d8457089e19c4000813d0dda140420d86ef0d9218f426d82290e26259467189788e2735240a081a50e96236467188ea8ddb04f4000815702d205b436b82f30ae61cd460285910cea19c437680510e261cfc3ab81ab0da2277a3abc14104521d4239fc299051e071427d86c9137e130c17b83dd0de6338c4838c2d13c11bb60ab813d02d20a6414786ed038a13ec33a86730ce2162c26b857e8ddb25a402580ab119904f60ab816902da1b5c1798591027a1bb4389896900962332389cd4900a22372376c295051e1bb209ec13d0e130a54147815702da1bb61238748827b1bb40ab816902da1b5c17985730e6e1b8c2c8802d05320a3c0e1813d0e123524477822d11a91c264b0870912da0d6464347098b3e2c6209ec13d0e111bb614a828f02ae05b412381690dae0bcc2c88675053219c437681c30f5e1c246a481ab0c9a239a384c6750ce223340d6864d12e91bb614a828f02ae05b412381690cea0a643398751038a13f426b84be8c9b13f42ca42f38b220a3c14a895f1306139c54789210c9a1cd460286ed048e266c1168cab19f60504024898b11a2260c4cd86470ce21c244c3835505e6218c2bd89968e1300040168d5d1856338c47f83dd1332086c66046ed8b22322c33a84610536115c22786ed13161c1e26b86ee8ddb260c54789210ce21b7c67d85d7034a08a42018ceb132e0e9462e88d08daf05b40b4815702e21ccc36b899312be260c326c7071336139c32689990cea1bb432889870a26337c27d839d132e16644c7470789ce191c28985110986261c364839d131e1c3c382c599131613f44cb470398ba070a36bc17102ae05b4399857314091b4627d85948d9319d433984dd097d16360d285948ae700b433a84610ce60a6c22b844f0ae6163426e86ef097e13f436486510a2631842cf876b13dd) (ReplayFast.packedGroup 6 0x35a444940a19a7a03d44a140758892245a02bc9bb00ae03fc449405793760a6422b828f052a11743fb899f00ea014c02b805900aa23cc0e1898113d2250c12281a90456042450d8427081a211203ac0751302307433a867308ae19c422e80a1083a140c5fd84bf02ca134c33240a193d203ac07c89bb0142286c3248405138221b207cc9bb01ee250a075c6750ce60cdc1958a0513a613e4074c4d1097d01d64dd87f701d2250c03a89e9048e03e203ac28f052a04ec12286750ce603ac03a8501020208b629484be820304ec000817c81d704ec000845708ba108462a817c81d304ec00089bb0fee267c07586d30e4a03a469e8a1b0c9213bc116817d0cea19cc62a84f70806184c2dd8a17099e12fa074c9bb0fee267c07586d50e2204ec147829913d204040748a11038a0e9405588f2848f0cc419589f7073a274a084c0010ce619c442187b7021222ca080c13b1376115c147829508ba091c20e810101fa245a074c05109e204ec33a8299051e19c427d8141045203a417984030e0503a627d8331066e0cac4fb8a0513a616b408480e8828313ec33986710e8618f42018315066e042450240eb81d627a42788cfb0dbe19b411481a50ea223ca075cd3d143613bc116833b028203ac50847f78fee05dc502881f068634d44e9481f82ee28143fb8059066e27a23fbc7f7103e05dc502481f937600044ad84c509ce194428887350e6630dc2c88c81151e245c6b089428c6712cc31947f782ba26023f1c3cf07f10876148828304391e8e0058cd48ddb0a7c3764763893a1a223abc2db0d1d0fd616883f483672a940d98b768e970b540f08bf68e7f07c413a8e0a8e270ae44ac470f83e216da384c2d518051c1e06b811884c70acc13144eb855a13aa357c1e10d5d0ef61528e1487770acc38343b987720eec1de470784e20bb2382c87d05d91bbe1d883711b951bb612d82e2870b0ec41c246d7858a0462131c2631635088615981f704c60882368c2a5113d1b3e24e84aa8d93126c20e46c18c021992358c49b083d1abe16a8c908d4f11fc33dc49b0955193619c834f068a2e7a304c49f08c917ee195833714a517361a18a588b1b129c2324537867a0cac52b4225857604bc1128be2872b0e543164507856a07ac4ce41e9856607a2258c1d518a10e565f68dec86e719642fd433b845a06ac0a042af808e006c44642a7898a143a14dc2af08da19ea125c02f0df5074e1fd8df107f906c601382f6834f11fc4ab41438a02337a09fc407128504f61588be71bd904de1aa8b4881d7069409e403d99c62ffc01e40af8ce619c428182390c69006633a86730fc5000600088930032055409f40a18ce619c428182430c79006600c898080eb19cc33888da8033000400c8892807b192c63f40198c9a050c00c86cf180a01d4057864d00321644399803d067601d436a824b008a074c27386750cde1abc287859701d6028409b88ba81d7193400c85910e6600f419d84e70a1e165c668863f008a050c0b3899f0ec61b5412581d30e22175c201867101d6069c31b84fb04ca1a9a0d3c6750cde22fc09bc1a1121503ae33a86710b1615cc50640758286193400c86d504961644399803d067601d402281d30e8a22ec35881b080eb1374339866f026d00f600c85910e661b3c602864d09ce050c0b386730cde00f407584dd00ea04de10b860107ee03ec48b40758d92137433a84610536115c2278137098201d44cc89e1069a167c37785130c8a284a01ec03d01d702bc35780eb034e00741a3843d05ed069e32589ca81d70d3c26340af8ce619bc10b84db0c020f744e984c3068e341a01ec3ab0ce619bc01e8075042e283c075863f015e0d3c289403d89ce19cc337803d042e283c075863f015e143201ec4e711d230944f08327007904de09b834d0a1e167c38241378cea118414d8457089e263c4eb89f10dde13f44f989ef0c82166c28640198c9a0d3c00c40af8b2e0a9c05789e880eb13044f888e913c100663268143003201d44e9801d072901d6022814302ce193400c899f19ca35242738145045204a40d281a700ea0dcc50488eb027a27843a88137127101d6022814302ce193400c899f0e76092c0e9873319ca352409481a5138e236445480750962336c493805b027a1fdc4df44b1938e19d433886d1139d0dce0a181670c9a00644cf81a70e6a301467f41a78d5e011467284e7028a08a409481a50a1e14442cb863f09620284283801d025207540d3804519ca139c0a28a190d46092c602894906e6341a283c6730ce2273c3a189c6896319c40568a0886e719bc33885d30b9e173425883730a6e1d94304886904de21721cac4c30ce619bc10b84db0c02283c1ee863f05ee2ffc26340198286059c00c899e81d71374339866f042e18041fb80fb11fd0066022864d09ce050c672839501d627bc2cf8507042e0854504890f098200642878d151431141e0228ce509ba139c0a282290cea118414d8457089e19c42838a0d0dde277c2c681d30d4f06c445b458d8d42092c645873b0bae144c201863f0c6d141e0228ce50ce619bc0d888b703a6092c39d80a10a26282431f8a0e81d70e5432686c9025206942738045028a050c339866f09f6141c2c681d30d4e03ac05086b1036222c445d859f1b6e283a358c4dd0cea19bc10b812f11760e6c2b540eb8c9a)) (q (ReplayFast.packedGroup 6 0x3594071489d8132349a0f7c2b503dd215e0da89b08d0311f41e086ce8af30d9428087b889db0bec42b43838af21a0427683a680ff0ffc03f82ef0705226e71d85ab0c37186c3b1472d8a5a1cb433146f580160f6a073c0b701cd074616582a1110a074437a40e780c2039a44bc3b706c1224e1378708911f032c48941ef83de25aa2c7c2a3113d14f60d8813f0839103626c8306844317bc1104387870e1aea12ac6210c2e12fa06dcd4301b503260fa825501910a6606c84fd058a036429e8e3b0a720a62049c40d0e620a9c16e84fd0b1d02360468093002517c633585430be21604285488d8b0203622c2c58513190c3e1088679007213541874883805e37e243ec1e104c50bae0c082eb02fd21c645a853290df126c670431f863a0c7c2598007061521b618584ae90d70c746f1886a8c071404301486b8b021d8a434c481020a126c33584d30a8610343b185811bae17cc2df810106f6271433c419f85ba067a433c17502e60dba432c49b10c7120425543878e2e0e1a430c10b0239120e2e584828b8311f42e0485d8226275406b472d83da04bc3db4483890621d439680bf0eba22ac6c148598a9212fa42bc52b07860dba244c25304ae215a069c03112ee034a13ec1df04f90b3e2368ddd059d109e16b82b90912109a427c409080a2bda426c0fd1441212e57b840515f9082e105889b02592126269853b097d1436262850c908f013467e484589360c92421c0970ac50e9623a83a49083126c214457788f615da40fc2b90a791fde29c85b68fcf060c016817c8d970fdc36545eb8a5217aa2fdc00b000e039a0ccc0010331133e19c85fa86e7133c1b944ad851212b233dc47b0cf51f8e15a88c4895f11ec3f14391899e12ba080c39102011d461ac8d628427084c08a80d48a8304144254293820e15020fcc29303f1083e000820e8e7707c44ac4731893e10343464725893e0ae416b8427884e31b2388c2d71c4519d61e983fa8353073c33a8aaf03522d72386c66f13511c16368870388ea21dc37b46d785ba0a7209ec2cb02791b5623f84aa8b5316a42d981c68da7386c25544ef84ca13ba366c49d08511b1624e8e1e845f2bcc1178b7a857b0af46054679891a1b5a33ac56f036606b40d58aa28c5b0cfc61d462784ea220230fc47b079e2f4c32a84208c270f1c40645d783ea25122e0c3c1095515de1e384aa8ae72a8456d45658cd6069c08e4537893e1cc2288c62907e5142e31582a687530ec41d444f989ee351a278c3b3076e1f9a277c14718a5132e3268537098f17ec527409b801a001c04d4457899e3022213c1b10d1910363158627097d0f8e453800b190d0e961528bd505c90cee14e85c10cf906be24e81ae85e70ff444783f8854f127c3444299891a19ac11c8ab2849b058433142478d6e1d543168be10cf1091615f867c833f127423f868d03621a3a0ccc199033e0a7211cc9ad045715742a584be836313ec63941458c3e10aa0a0c05f063d04fe29c84fd097d0466295865a822314b42db4109893635c2080c53b00f20dea07cc2b30e0903ae19084b906f5036624f861d0d1102be1338c52814300c46644089805e0c22040c6750cde13342b14075808a1b1202bc07100560462027c4790221006603a804f140a00644f48057067205e44494075809e281402b8075009e281433a86730102284427984cd097d02062b7813b009e281402b8675053219cc147867102ea267c0e281ab109e15c445c884c80eb058c4c0404f803227a402b800112b6115c338845d098a0cdc0408a11009e286c20e84050c8a21c4436826d0ae215dc2858860809f0204508801913d20cdc02b8671009e02bc4c08573096601d431b8229047604fc1794075803227a40408a11066e00044ad84c501b2267c27280570806175c0b980750036224a027c33709ca00044ad84c50c7e19542888a170e6a1ccc61b8c8b0112013c1d28917128623cc058823b00b61b340738981080605844418892810300644f4833709ca015c33984570ce21174040898109fe02845fd823902c2195431e8893142e100c4418ce70e8902863398675003227a40408981194213fc19b850900ae093c22b866f08ba286c20e84050c8a21bc436865b0bda172c46084d910b221ac4e983e307ce37cc0fa826d10c1020619b800112b613140288081143639e46738cf081030144000895b066e139426284fb0ae618fc2638d590e6608a4645814080eb00044ad86750cde1c343888c370e76317c15381930b2e159200cc0a11436115c147829508ba00644e9807512861084204832313020934117886106860d145028d7b112501d600c80a1143601d46ba8a0480eb00044ad89d30996009c02b86730cde138c3228343007a357463f8a17122e1cd410c8c0503620f7424540198142006428284f7140a01d4040834f112603a60178c868103028400c850509ee01d40318981010203e4449407594362814322898108ae0a3c14a845d128610841268409045e219407880750cb500660508a1b0002256c22b845d01d2281426280eb1cf21ccc2c880191286108466d83231301006605080e901d6018c07c88930102260426a8018810300044ad8a1b140a131473c87330b22138c02280fb028a020448b40f980c634d2075c0e9140a0d3c1a48893073a27da074c6750ce603a2050c5010142) (ReplayFast.packedGroup 6 0x24a4071474b8e962014063880e8e97030c062885a8a23160428842938a2216041498a8d1bae1bd456f88bb03211cae14182ec8e5317bc332472583aa1fea119c5430a9e08ca357c591108d1a3e09788dc8d1b245c06b465381be1e0a047c08f0c5b10c43c6460b90fa1e02150c60b105509ee2428e3c832f075c0cb4135826a06120cbc2a1162609ec0cb461f806e05fa2c1c3d50ff112960f38583121112463888124811f23ac54f808f0946049415b895c88d71da4042877c8767160c25241978e0202140cb408f811e1e221d7c57b07661e7a047c3af011d11a6220883a811f023c234846b0f7a1e64248872a88d723ac54e871108d61e5a2f9c441107903b60768a4c8bd30184070451992721072252c5190b6d11a654e8469094a277421c87e8894b1f24234c4690f2e1dfc235c46b0926129439484f18ec22212277c571104511a654e8725091a2a7a03eccad00f9115e1e787c48553126c30f420d85520832212c2bb1bf90fd6248889687970a845e8423d847a27b21dcc08f0f190e461aa8d8884fb062413e42cf8ca6115a15fc2d909dd0a9e261862c83c30d0c596403d868600f20d9c1b301b1072e15f85f30cf906ce446857d054d062e0c5818d06f506662ef85ed097d04e60148d86806704e401b80330cf100a601488c4812b05f45948182811f06cc2ac84a3153a023c0f082b505aa06cc2f48189012a047c34a8097039606640d141b3953a023c0f082b510a2023c1678a9d094617a40f082b505aa0bb40c481b30aa6083c3f2874a83670e4404782cf10a6155c0d94391811e25cc54e42cf953a023c0f082b510a22a7425188a3153a023c16784a30bd225cc15a82d503121a540e586d70e1a06ca167ca9d011e128c2f488a30d5e31bc27f897303c20ad416a82ed031223cc0aa88dd0a72162c338849f0d1a1b5c2a0842483671e541678796811f23ac54e808f04ea14b44e68662835b13dc20e408f8156023a0d4c9f91161023e251811f09462a7445181b3035a07ac1dc80ad0796158424388330196241406682fb011e0c64036836b07221dfc211806103510f2e3f588568773127c16b868e836706b454e82b503d6214438888810a9a11a43f583f4835b2a740f584a309e20f2c5b98aad03660b5c0d641b38772128c2f48a9d114613c41e58aad03d62dcc15a8851023e121c0d981ad8efe02b40d68bc287730ee454e82b503d61fbc17682d710ad1fbe1dc8a9d05ce1fbc42bc3f508d61e223f7c49f0d1f1a34347862b1a0911a623489dd0fdd215604881131c390fd63c8877f07ea1e5a3f1c4cd0a651d2e2bf81b51165025615a81e1031202542af82d518de1abc4a484ff12fe14e425f41cb8fc609bc15a81e110a20b544fc81cb10ad109613781e103120ad42e289f912f6237447d8155084a1d2a076c0ed15fd06ce24f8854835306a40d94945928a108a43dcb7317862c1c5418bc116b62d1c6d184e1035621ea398c2d70e611d0e3a184fb19d11c1e211841d19ae0f3c383420984122b1a4a7c189012a06242af81490b0e25fc047485785aa07840c482b504062fc442b874a92931abc0a4808e82a3054470146098ce21822341c49f0d05251e25b8bf2928b0f5431a421d825e08745f1493b879e251449d8070928b00bc01583fa9277015402c8dea9273354420f4935889a112c3e38dd1083d24c6099817e9257274425f49278ce6238a491c36506da00bc59e49219aea1072426ca3b01fe213248ec4b315c124666d389f90cc1245e0838c2e922b1194487c53b0ac5026e04d8d26921709d44e1490786be19de35486768b2b16dc3fb85948d8331d4360488184ea300444085310f6e136c12a48ff84aa198a47dc4d7034523e62df894691e711744ca829c80fb004c048807c841b07d4061820c91830d3c1a18a508e5b09cc39642a791820a9a463c3cf1575217e1b2802f06d9214e24f8e1e8fdb17b429086648f930ebc3f64537879e10740318ce0854f187432d852b079e127c30e8537054e2f7c20e47c5858611341ea85ff0cf912263e484890fe1175e08388f884a309442eb408f918e023c009412182421dd406187c48fd70edc1d787ea8daf19c40c486d68f9b097c3e6453f80b6306212ec53f13490966429825904ba217a0c0c1811b420daa477ca070d1d2156346868f1c2227fa429c25904be096c42a425d84ba214a475c4410f251fb622087ec91d31b443ea47e9875e1fa2473c2c1020a0a7443c81890b291f1e2268b3e89131ff42ea87c684b3096424448e38abe153425f48c7918e004a1bbc377182d23760c481df03451c1e22683d70e0d236e28e8527097d236657f80f5149923561ea842091a32c1c07a8a5e919b03ac23248c7995a35da098c18903be04c2462c02b0cf1022e06b8013011619e22e4c3d50b9122fe00883d71b9d22ee00480d70cf104c616081308123022c04845ff8aba17fa45cc1fd0e1922de02c8b1e916b0dec25e84b90c6922ce0c481e303450b3e3c08783059e1e4a458ccad053922b602f8012915719ac71d86590b0616da119c6290465003e007800701ad03b60768aca87d72a0453d83eb14d1039e07381c28123024400946158c2a161a447c3d3111d170e2e18d548e8f026c657472b88da1294395872e8e47126448845d98bb21d1c39146f58ce63162186c6f5061922a61e386ce914f))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc38082f9030e04720ccc199058a0ae408e4199833215542ab82f913921c0408e84cf1a42302a0ccc5550aca179c2ed862b1bad04ce1e486a681b3387c338861d01b206641cb85ad0afa16bc28c8cd70cb60e0c64380e102fe018c713813312550e5e30e80d9084610842d6857d0b5e30746b483d50cb612fc26d817e801f12043678105028a127433882f90cd638c42ed83c907160e5c2328679016a003c1ed80e10ff108de6cc88ce829f14ec2eb40dd82c6058406e836d162e08dc66b8297082e0dbc255867b188503760b081630d1e037209dc30b0d260c2206ecc1d0d7208dc0308b1702760374351860508320fd4412824f029e1ba435b84ab08fe11ec418846310591ae611b8061162e1a8c20c83f510c6200a351c0e10172107424d83f48a33127c030851901720382347cc1d0afd1a2e37d84d919be0fb41ba830a8cfb2d7c5c6859f1725192602f8a98892711e424944cf858a24cc2aa800f099d083635c820c8c671a3c6b445d3902a174c40945c9896e18ca071c5c91312038a316c37f18ee2cd4047462b8a560f1c27e84fb1246046230ac86d095e00e45fe45ff95e603c456245f38ada0354090848989122b5a2e6c7cd0fba095c3e8420b8cfa082c2ff423f821208fc6f545898ab621622c2caf901ea291a2bfc57f06960d241988a588aff214c1a783391761024e71c80928a3b213c5c342db85b61fa2276c405080e2c22264c5630bee13541ff44938dde37b2239c8bd06d5063624e828b031206344778dae88e30b2c3d8446d879e0f5c06b424588fe0912234c5ef17f9111613986628883104c45a8464887f0be471880d6887302ec232443183ca1dfa1dfc4b312010abe56a8b0b01de2e4a129c0df104d07d674189b8830f00cc0bf412d84a607d42ea875880eb0ce400d807509921db415786a30d4230dc2c8812d0dbe061c67d408f811e0efa213c08f08890fd6047882e852f023c3c741ff85620aac3b7415180c601541b4414d83be05340a8898d07720b0415a811c82a3077c16c8005031226342a9857f0dea0ad414b84a10b0a07fc473811c829b077c1fa82c102a20fd421382d90582062408286f503be263413e8587195e04cc266814c884f26f44c643f58e8e09f2027c2cb009d05462a9800502a10ee60c48472876f18ac2c4437786ee0eba11cc47f04710ebe16e8dae86ef1854710436186c21a2c5c7864917910d862e586430d16193c5c842d1858232b404881a2859b1c943de42b788e22f62150c1df12a90a6e16682a083c702cc595411f81c2215a047ca9f023e2a7416a82b709da078c24984310772023c3be83b706c1023e54e808f053623aa047ca9d011e10c43c68439106610fc21387f2853727743ca41e3953a0adc08f895d07ea17ca0a8c18905b21bd42bf818905b21bd40a881e2823f1dfc54f829b07ea1e5c08f8781011e10e43c588850eca1d543f3879508da1bf41d7879306ee1e1a14dc3f516721e443bf87970e7a1d9c34f87650eaa0b4421883b90efa0a6c2e684390f2a1e143c589dd11d5109e13a851c87eb2a741fa808f084e127c31643f58df20fd4388862c87eb21f4234879108820fd440c487d85ae2a7c15b84ed8e7623aa1bbc52b078613b417d888f06ca01640468c7d06ee252a150c2a10ffd208602a80e283c7078c5fb47f99c460a24101827f0c3a03643fc87c70bca19f23cfc00702a5148618087b889df14842778820870b15541c247018aae1c022c1c1070f3d080e30b8582817702ec101485d837e253a40fc85d01a90e0e08388be867712641c1420b8ce60cea011c023041513be29084ee8a3b207c2ad85490a3a23fa1d7c2d1075d19362808d468a4712cc29145cd91ee1e42267c9290cf1131e263864d099e1732434cb07080e2ed242dc3c307661512148cb0713fa2e32073c29101cd215e4a2841e90730acc4494807831e35da2efc4b7096618f208fc431023d15ee2988184823f047c3c645218af615d441c411f823e23aa251c52d0cc9047e251811f11ea10e43c54519981a1462133c26712dd06662ef861d111a03642be8199097e148432d43b7876e1e423f3c555011d1be621883b88d530acc13788d28b8f12ec45242038b8e080a2e7c5cf100d03b635480ec82fb05f43f3860e8a47148c37c460798ce198a166c6070c221f42118c6191299061e0fa82cd030e08c23e4c85711821f2242bc33d06920d2c529485394ba0cdc52b484780720c2a41ec829167920ee03180e2905734bc41f86009047134c714856a900b201407e80ff1445201656480fb1495182627d84be8bf717ec2fe42ad855a386226bc3cf0c110bce1e782f28067135c019407780ee36a23fdc3b107011fe609f842284f70f3c13d47ef8586152c54647eb86262bb2380c1a70bb6375c28b82f904ea07c44a88503121518a623d83fc848f0ac4123442b8c5210aa30dc17f0bc7282c6af431d8bc6375a0a0c141063917c62c0861a870b17c4434408588ee02143808dd307091fa631486908fcb034c07c47c9974a0d1452e414182821a3a3e2c69501151e7e0c482d91171131e32684c68d1f13f460e81c68a230dbc27b8366891b2e0c53c837f17190aee08282c10dad0a4e30e876284670aec34741cb8a9e155c2468543058a041433882db039608cc149420b8992082a0e5c543039612cc28847999646) (q (ReplayFast.packedGroup 6 0x141c21882ad0ef91cc61388c71093a17bc6a686650a6239aa38fc59909c2023c38f84788bef2c142048bbc8acb2e242b280ff14b515965c480fd01ee2b3c6b08b048a6724b4690450f86f6133416e8bf50a661a2226bc7f70ac90dee266887081a311ec0d78c71093a19c41e787310706135c287837b0eae00242fb80d08bf72e4c5c1832d17110cbe5c4832f1705179e571856880af349c02b453389e620fc299428587e23672141c5fb0bcd09fe1c48039199607ea107c285050609fc0bf820f03051ef628a8d488f7701146d58e508f67110c3c946818d020ce41a28ba28e131bbc384408d811a294419c8b9c8f631f743dd81d50f211e7e21a878c80830104035478f908e332c3c3c4b30eb31ca400683208eaf0f3c24d8615095e12cc394800d0642107c20e862f18310d1e5d48a5f068e2f02293c7570a4e0d0419f8a488eaf2dfc52383471715149e522834d1701148625985270a411d1e62784c68e7b1cf4194833514a91cf652d83411745174e2e9880a8e5b09942b64729896a0c0c1bd47258e4a2ea41a58a548e4b0cf41a28a5e815f1894057432f865e2932388c6cd10191c2e23b8dcc8b4b07542d246f98c5a0ce437c408d94be0cbc5da401387820bec447836506de0164037808d002631f403d88068d1b062416c870b0d191c061c48cca8df3296c1a78bb8890b0ce41958a3c864f12141a183268ddf09fc69446e995e6101c5b746d38986008417b46cd878e0a5a35cc0b911791a8e16c818911911a4e24d8b428d1f1a3c20484051521081e1038ad08d1f2aac2038a948d171d2407645ad997a16b40e3468194aa0cac52d464394c20d0c52a462d94c20cdc52d438d9b3207ec3cf817a80f301e41c6431d863a0912215c42b0afa1d5a10fc47b079e37ac10f8464871b0e341bd46298c52290419c8b688c530cc41a58a3e8c3b00bc18584b31ad1182609286b08833044c20c451d9096101c28e45e582c2058c26745c3878e1a9a2d8c7a30132229a2b2c6650cc613b42db41e983d207bc39645238c26237c29c84ed11c9145e3b28dd88a270f0463e450f902212b431444ed8b7a1822256c4fb19bd127e24f833106562e9a24fcba1067a2eca0e9c47b03a5124619e8baa8127126c0498dea890b2d8c1958b6a864f0cdc5b0406b864e01aa23cc3270a1d023e193808e85ef0c9c17b42f5864e0bd2213c327084d0c56193831488e70c9c2894345868a1e1a1a3c3470f0d0d0e1a18786876b0ed43c343ad875a1e1a221c4430f0d0d061a08786867f0cfc3c3434b86961e1a21ac4350f0d10ce219878686730ce43c34337866e1e1a19ac3350f0d0cce199878686630cc43c3432f865e1e1a196c32d0f0d0cae195878686530ca43c3434f869e1e1a1a6c34d0f0d0d261a487868367077c0d9446b89da16c2222cc270a2d039e14480e687870f0c29143fb84de11aa11fc49b047d0ede19f862c85f312142b242998826170a122c245052d0a4e24f83b6848f0be414b420388f2091a0d9c2dd10b9039e25680e6824f134442340d98f4617f2049c47b093621bc1e78bfd0a020fec19080070d15003e30e844509220a4c71281b301b21b3434080931a5e20fc0078601024e196a06cc49103661204711827f051238941498145093e036432189330cd61fe400782990406179429e830f024e0f5c23940d98922127c0d984810956051444688a901b1190e2488e250526111430e86430f0e14c432d80931055190e248849f036612042558327079116161e4836e83671c4408e40938922388c1468e250526127c30e81b308f604241e7883f01250cf619e8786888b111414b45438a861612315cce1079e24822d2c5a518a1111671282930c3a049c222443b88761e1a30dc61711a917ee203840515e1179e576840916d9176e0c482b505aa0a722d8cb0308122eda282c5050c0e16bc332450580aa02c40708cc304da25ba179c0b10a620bcc13a811b126e1ca44da42f385e614142d7c36b099e0f0409145058162319c031866304d60382179c66504d609c408d80d50bf611ec179403b89ba00ec60e8351052e32e425580658a0a01944224117822e027a2bfc7c30edd15962f087b28a8703fc2a1436f8f920dbc3c3454f88ee08321c3c477070e04322a1c0f7145514660008c3d1b320e2447e45179a82351c0e145038fd61e1a189c3130f0d136e14d878c899f0db4265c57f0f0d0da61b484cb0f0d131e263878685e30bc43c3421f80f622b20b5c66502d6087a235c1eb025e1f8220cc97b1341105e1e78be487eb16fc2454397886e1e3216fc2df179619145e742df8c96190c5e6422f95ae2b643208ad483c708bc5a741918cbe23e433141879c620472092c44d164d044624d86d280ef11ac3c44033852e1c0408e8111024a0a5c2ab82f90aaa19ac0198e3b1c62046c2a185db0cb217c403b84a50296061c0f388aa830f0f1c2d9861a80ef0b14082866f00ed044614b855705f204440c3866b1c7616cc2d886630a0625420c3c11d0e020a5a088c297030e1554380852d0222079c33285e7023a150c09282970aae0be43378105058a19ac44d85db00ef0b7c03b8679138a06440f14077964601da092c54f0a861e940928e3b0a2e09b43314125824a1c0408e4125824a07c44f14187830e0a5a0ccc83d0f71061e2d5854f0b4e155c0cc85650bb6) (ReplayFast.packedGroup 6 0x964160819f03ed033614b80cd0026046c01f827704b21584160819f0cde1204082822b0936082c09881df02f607a413e8109079e13d406d427d852e0b0466081a1181507a614b849b03d203b46f580d684571e3407286370a39082e14b849b0cde1204082836b061e042460d8441001a3082066c013023600fc13b8557019a342409940cd8026046c01f8277019a13dc09940cd852e0334009811b007e1584160819f026209dc12c81b103ef1e340728637039b0a6c3298afc83630a5c337848109360c640d8808b8a960e0c04541b1852e126c3378481020a15741e782f91c6e119425f8379182d04ce0ef8182819b004c08d803f04ee09642b08557019a04cc3f182b08267033413b82590aae13dc15840cd861e0334627403f807e06c409c813283630a5c11c84fd1c620c6c09887c503ed04ce14b803f04721584718830f0aae13dc2c2403f852e08e425c85611c620c3c24089ad0aae004c01f836b09ea236c02d813301c9016e211879e807f0a5c02d8239007e07da02dc0291c62014c3e2403f852e120416080130ac238c4187802900b608e428f81df0972137c31f85570cde064c0d88663079205b403688dd011632bc01f849b070500fe3c680e5050611ac2b9868f098a228439a8733186e164401f866d16a61024574405b852e08e428f8df70d4e248c3cf4013852e062416c80130ac2016c7188239061e082c0148a0b039a13cc27e836a84170a5c02d801304721584718830f0b060b641608189087e022c605819d038a309c35184f306d5016e14b80130b060b6408281890e1a0b0437a8481131a04c413e855d00b6082c14b8583026209f44c6856104ba077c160819f0aae19bc082818905b21bd410f8445157a09241158399058204141b4422b89e608aa1b4c29700a619bc1b484a71bea0fb41b54399852e155c160809105a219e40b7816d06d20f242d78df486d30da41b68c4e80b70a5c02d8db5011604fc11f40138026121c0a6436b86d6131a1c0c0271a9d0cee14b8481020a0e2c2c64013852e04140c482d905821bd40a6898d026209f40ef8559012e157c2c381a30182307c00084f30d1a004c2f186f8843f0a5c24d821e865b2bfc2038b8885630f24293411b82360a5a156c59916ed08de11b848516c108de2428345147d088630c8990842f13541b74203854a0b2c17189110dee111c43b41ab800e2cca02fc05f1851050e0a18551007614bc51681ab0406060c10a821704e6287c51883e90c961fc2101c6cd1456079c2d58a2f01560e8c50e41ab828615442978a2d0076289c27384dd05f617d42b581ab01da060c06781f1023906ae29a83dd040a099410a821704e60a5c5188bfd0c9613042ec86390b7628ca0a1c52f09ba1b340f681ab1462050c2ac8da10b6e177409f41ab83da28a42978a2d0076289c2cb864b08e61ef439b8739143a1b8c39081930076289c2cb85591b420f740d5414383da28a4097803b144e14bc51685970ab2151c2ab8da10286171c51982970c8a21bc3de8d47143906ae0ec84270356100c3248a2e83ef077c48441e987ae1ac20c5c34f06922902087ca4306962dc2068cbbf06862e9a064c643069e0d145d640c3899a2fd2052c0a513d60d3c44440a586960d24445408d8e7a0232041cdd70b120f22002c04b010600143cb87830f1603243548780800b0a5c23d81f1012a042c3c487970ce2127463882d7035e16042be8577075a0dc4385877d056a001406887db19de323c2e2818b0539012e0258297012a020c0528783087a1e2c23d83cf0406145a052c7830f1a19fc31b84db01be03945884083812a1e4a025c04b0f2207c413180950f261e045f4875d0d3a0294041877e814b07c413187810f262fa427887528107042c1ca8b150186182a025c789056238543ad869b0e2e1d4c38c87610cce11dc0818371076215c424c849317d60cec44283a907021bc42d083a701060cb4205804b014a1acc18a4095821e07a404a416b84d60acc2f781f702d6098a0f4c9dd03d202fc06182210f01025604a8782821f02543c182370216048408789e303d1043e08782718f1a099e216878a821f0a5c3c481ef0f2208dc135810b024207a40e7814508ee18943538663075614243c08797021e1aec34d85710b4508de123878b018a07a2057c0af02be099a0f7c09503e207bc131878283df09c404a82ad03de10ec3e741ef84e207bc0198823046d0ab61388033012a14ac156826b03de208c33242ad8f9e1f0436c87d284e30a5c0f88033012a11ec13885770d9a14ac22987f70fae07bc3c14271806602543c487950f060dc41d681ef0e161df211bc2750945025614b809513ba0ab4114823704e217bc332865f09ea0e6405f81e8873311ec23483d1073108de3c080c303d1025604a878a83d30e543ca4095818a0eec13882b307ba08a414b810b0f1220e41fd81e90e76027c1448153046e0bc404a807714cd0256496809482a707c413887ed0a45025629681f11a42025439f81531c2619721fdc3bb048e20e43bf827105660f7408587890f2210c41fd81eb025e17b43f28dc8886313ac3be43bb87761e0421885d50f2910c62a7878887770a5c3c48477034e172c1068780855b1e2423b82ad001e1e343c0820d086a172c31342ad852e1c9c3c487310f2a0b5c1dd81f10f221e2c23186bb0db6))) (q (ReplayFast.packedGroup 6 0xb040c488dd11f605640ab853b0ac60e3c19d836e80030a5c01f8013029600a411c814903be04c41608189001e185c02d800100be01cc47d88e3121d01ce0988013029200fc014800f00b60004080805e8003052c0a482c10002128446e892709aa020414a885508360daa02fc29709360b04240810508ca175c23680911815016e14b849b029605240ef813105820624240810502ae237416883d7183e04045a081b4807f0a5c009814b005208e40a481df028e04c42408105007e126c02f805b02c205940ab866105a2134c1eb84a11229017e14b849b090204142438927183211b4719846480b700a401f805b07920a5c0098149090214c402f807d012201cc0658e3680fb0b0446e81550cc501ce14b85310936004c0a582390902041432d810107e9017e14b849b0026051c160835102120844383405b852e00a40ef801302360b0402d85310dce133c01d88dd0af6347410880dd0551016e14b802909361204009814b047205240ef813105820624274801906de056426682d1029e158a01fc297007e004c0a380e500520ebc0a58149130a14c462a805a807f0a5c01f80130052052c11c82c1090204140b0815502c6237404b805f0bca0dbc0328be50421017e02f82111a820daa02fc297012e120408284a717c900fe14b8013028e00a40a58239029204c41608189020a116c22e80bb053a06ec03e83d307b200fc0b1848b0cb500fe14b845b08a6120408281908053004c0a58149028e04c408d82c10312041412c8277005201cc02f845b08ba0a740dd807d07ae02e41ec863d007d017e14b80130052051c08d81310292017c46b86730c6e126c25e8481010e107c60c80e1090e0e0a043c2970052004c0a386370936046c13b81310902106c25588b70151017e14b827704b2017c0728c190936107404388b70ced021e432829680bf017c14b4073852e00a40098147023609dc12c814b0292077c160818905120a5405d823d00e6245c708881f10de35041154073852e0b046058091040218d402fc03f0936108201fc1cd0f1900a614b8013028e0b0408286d7017600a46058e21052e1274338854080530a5c014810505821b5c16e849d033e19c4009814903be051c0c489171c2202441dc8c6480530a5c08282c10dae127400981470366121c7088c648027004c08d805f04ee00fc33b829700e6004c08d805f04ee00fc09984cd026200a4043835701520d740728cc1093611b420e8cc7095d021e14b80130236017c13b803f090202a4255849b01c901ce009811b00be09dc01f825900e629341a58b8c80e70a5c08d803f00be004c12c827700e6077c0bd8105015203946f2849b0a320cba039c013007e046c02f82770ced017e01f80730cee0a5c00980b319ae3304043849b183214dc236805f00e6120408285eb04aa38e40ef81c6816701cc01f80a991b203fc34c405f852e021c24d8073007e004c1608189020a1a2c29f861b016602a414e81b700be02d41e7881e80bf0a5c24d8481020a1ac402f8464815300fc03982a10031021e3c68073007e0a8421a4073852e00fc16080731816121c05480cd010d04ae08588c31469042e07d80f51561021e0ef8086819b14c429683c8815302a4373872481530a5c24382c11816077c0c484e90a62021e0d0817e80e7046c0ef82c1031202a468e81a302de00fc1b784cf03be0624160811b1a3a068c000813100260414039853f0d2a035c365821f0c9a196a039c29706de133c0ef82c10312068c24086cf0c7e064c08581a5038e03042cb855909d23684255867b0d561e343298143019a2bbc5498a6f03b201cc00b80870dc1033623987330e6e1644371812903b22b9a054c297015214c41e383c1052e00fc0ef817f000224c4098802902360b0424081051a3a129c1dc891d0ac6071c29d869508ca035c23683ef1a8e0daa054c11b0026077c098803f0582062468e81a3000230940b7836b01520f2419d846d028102a614b84a70b5205043a48603011711b4210403f83be00fa036c059153100fe14b80a90116004c01f802902360b040c480cd11ba025c68e890d03860a2416e89bd0b52049405e809100da1e7a066c0a90262046c0458013031205b40b880cd1abe2d2409540cd82e205b400080a90262046c045878d002600fc1608189020a01b454c80cd0257070c16e81390cc631d444a40cd8312070434a829d035224640d840a9852e04c408d808b0f1a004c01f8029058206240e381c500a6357c48680a918520a3c0958c0b034623ec4e2851302da05c406684a70b6e158c48e84bd1a8e18f44c281b184b21472066c297121a014c05489c51abe30a42898481020a332c23283f1019a0d941e3891d130a04e612c822a819b014c3c688b7064a193426f891d0cc20d842cb825901e62bec57a8a6d0e9a2be2045c297002600fc240849b011600ac236841f116e12aa045c1df052e0b04605890d090e004c01f818903860a2442a805900da0a5c30485a9079100fe14b82c10312039435c88bd03be126c05886951816071c0e1828f0a8100a614b801305821204082866f0ac200fc06681e90936077c01486b9117a015423280b1181632bc63581c680530a5c2b081e9005204e40fb4029852e00a4036808b18360d5418b81b081170a5c24d866f0902022a0fbc4570d6107a614b811b04ee) (q (ReplayFast.packedGroup 6 0x2b5a086c6a9023602ec0c881210176064408d80d5009e03840a7828f0911013e366852b009e02ec00781b1035e06f4081c82918861ee2027c04f020607c413588df09a6087a081c1030d9a00fc3c68521009e14ac01986cd04da198c26b8605039e0dda081c04f0a5609b4331862311be117c29586cd18b60c1c0cc404f8232077c366803f060e119c043812d0f120ba401981530206013c06287d90fe61fd412b813c820721fc3e9404f8d9a0464183846705d200cc0ef80870f1200fc0968153021a1ad4081804f10021fcc334849906e21bc41ef8386809f1b3408c830708ce0ba401981df010e1e2401f812d02a6043435a81030cce08d42e588df009e1f7c3ec849906e21bc41f08386809f093c3668119007e0ba402787f504a209cc3e541538ee61dec3bc877105960a9412b870305c504b60198153012a04843b787790ee21dd4155812c8233080c08c85df05ce1e121bfc11b0f09080e019878d0232177c30286cd0a561e541bf80330f2a0e0c0e787110ade080c3cb43838d7a1e5a1bfc24f09ae073c35e82570fa9046608c85cb05d200cc3cb83830f1a125c3ca82a506fd0e0e3c2803302361da411a879485d31e5c174811b0d9a021c04b878500660c1c3c68795054a123c1bfc7830c220dfa174c2e9006604742ac822c85d30ba403b437f84ae11c2174c1df07860474173c1f1043e0b9c174873a8263217c1b284d502610dee0f6856a857b0ac415e8ba285630cac15843798f120ec43c843778f2a1e5c35e878486eb0d0419f8a6086d329541a68bac84a7094c41a4361960e0cfc585433b89e6326a197c36f0166032213fc27f0ffd0c1e066809683fb20ec07281fd16ad09fe3bb804b0ff908b63cb879500961da2093c27f024d0706066861b06ea08b2075c31f019a0cbc09d8009000e0c8407584b3060e0fb40e0432f8f1e1a5a18dc2f3063310ec3c5430b84c2162a184c4f3099a341401d8c1e80eb2b945828aeb146a250449e8075161d0be617c834b06722ed217cca5b0662297a16ec7a302550b6e25985290fc50b3e63186f8856b13cc3f141db83b606a214ac4b909660b6c60c4261835206cc69742558b32167c5b24223814e07cc193405b80b62d8c1a28a428053081c01484350f1a074e06681ab98b6025a052c0a5035630c2052c067063e00641e780cd017a029423287870616211c00381d280cf318c1838089061212cc03384ce840f0eb43c4402985c210d43c680cd05ba0234150817902e205dc12a8b4705e6025c2268081010e24d4014809b00aa358416780710446081c646849f0016355c36386eb189a335c1768229056a09842bf829485e7033417942dd819a0b74267808905e702f449d42dd807e318a16cc52d00fa025c06682d18f1a10cc3c9403b817606dc01d420983aa1dfa103c209040d0aa656580f115fd0a86154834905410aa61548331067a2e7a154c2a917490af61a18bb885630cdc5d642a986562ec2150c33706862e7214dc08f166a1b920e9c0bd03a6029400488cc852f0ed43c842959502193c53b4259819a09620d6c0cd0fc6030c0d6428f89a63022141c3cf040103460688349092109f65b3837f14e9096605e841684ab0954039c33100e509565bf832b1709054e0a98296847f306c14b423d8c120a5a11cc42b052d08ae2e18296843f148c14b420b8d620a5a0e9c1d3052d0806408829683ef1a4c14b406580ca0a5a0f4c2f3052d024e049829683bf210414b41d98a0a0a5a0e6cc07052d07266fa8296838b170414b4125824a0a5a09dc13b052d070e11f82968383185414b411182220a5a0decd4d052d06360c6829683771b5414b41b786ee0a5a0dac239052d06ce1d78296836317c414b41af91520a5a0d4c763052d069e435829683471b3c14b419f870a0a5a0c8c577052d0626710829682f70af414b41598d8a0a5a0a2c145052d053e0d782968213042414b414b97fa0a5a0a1c1a7052d050635682968273302c14b413388520a5a098ccb9052d0386393829681bb31c414b40cd89360a5a05ec47b052d02ee24e8296816b0f1414b40b387820a5a04bc4ab052d024625482968117129c14b408789020a5a040c47f052d01f623e829680e70cf45be405b869e0d0c51e403f8cf60a5a01dc2dd06f500a636482968027070c0e48bef1941000614b80130292051c0008029007e1b144e688d700b630641ea814b12c6077c09886b100e60b4406b803b095d01ce14b8013028e0004014803f0d8a273446b8673097a126c2ac84810705016e14b8673097a126c2ac82c10902302c1c18090807f00a40008559002605240a38131007e016c0a58e0280b70a5c1608c0b0122126c24084bd0ce60e0a01fc297093630640454029852e000436280130296051c08d82c1005200fc459815902aa03943c6898504b2073201fc0130002052408d8091028e03940a58e0307b2080468e80bc80530a5c2ac86c5029605240ef814702620b040c481050c6e18f429686730b8a350414e81bd0c2601c43a34001852e004c0a5814705821204082803f0002016c039863d0bbe12f40148c8f11ba0194253815902ae133a014c2970026052c0a38001007e016c039863d097a177c0148239108501ce14b82c109020414338849d08721b5a02dc10100b5017e68e80ec80b70a5c230845b0026052c014823903be) (ReplayFast.packedGroup 6 0x2a5c05581bf15d61e3402284051621005e58580570082008c5808355146a00941d5812b0072048c0188b0f14e213043258017019e2bac03280970322310a02bc02506f10106020802500462c0449f89430c7603ac51a833516090096012805706622c1202bc057004a008c58083ab00d730c45eb8007007e07ea02bc0250083008c5808b0b069a0ccc51a8d89160900960118b010292071405d80251616010451a8137160a0e8454b878d01561014588839f161a06e40df8af315d6167c022c4fb0a7212b460f8b0f009e130402b404186fa05240e28025161602ec1d58069099e35045758045008229c400b806b0d421a942c8871d0252023c2ba859701822c32020c069006203ec558402580462c041a9804080470cf403680250292008c17783ab038a023405d84f9012101b6012802306b601060e28b0501760cec1cf8b0c804b0de4011852f0679008e585802502162bcc0ee8a710046165c2cc819d00822c32012c06d004a008a036c3ab06c20bbc0e6845503890096585859f15e61664586859707560d840ce80410292009404c8a99156a2c141d08a96804b2c2c2cb8599161a167c579819d00820eac1b0814905de00941df87b8804b0eac58585970b322c342cf8af3033a010429c855b0cd602d44978a9707422c1427e830b027d008e1d5836105de01ec0128791125e2a5c1d18b0d0b56008a012c07b1616130c1d5836106fa023c38d8c0505ea0094558814906fa2c2c0508a9707422c14036871f161902863c88559014101ee1d58361161628d403d801d06fa320c59a808e82172c2c19e807b0756073c2cf809f14e2008e177836500b22c2c3c885b709fa2a641838111007e021c08b819f01a606847018b0f15622b942dc864b07ca008a04fc59f076d01ee51a834105de0eac1b7808d0a2201ec18380970176351c048c33b152e0e8c586407b83ba29c41a08087017a045c0c981a115ca0e041f380d3156101062f3809e806f29c465a8a96801328d407d8ab1146a0d3c0048b110a020d44580803114e2005c49f89430152022c048803715d6139c01e8b0f0b7a212420a828508c900de0048b1106a22c040598017127e250c6a08155082a056c5728e2f15e601ec6df8a970d860102018c10b006e2bac6a08a35069e02cc1a880091622103c018809102260fe4069410b8a120dbc51a8b07069a042c575839b09ce28d41a68cb5024602a454b8b0f0c96130406788a100361ccc572859102ce19b4579410b8226019404b81c5017a034a01bca35069e28d427380b306a22c0400e803d161e00c60548219083100261ab8b0b01160d641a88b010256138c3028a35003a00f4587803115d635043e384210152002410c846c806328d400e84c30c8a033a004c1af06ae2c2c1a88b0106b228d405980a9021624fc4a18009000e00c401b8a7115ca38bc0e181b11621070e20a8c128363130c00e84e30c8a228439a8c371b7e2bcc0ad80cf15d506be0d7839116020d0c2008b0a835f24fc4a18a35068a0d3c5808b0b024e04aa0d3c3890b7e136423283ed061906960d383370349069e445833913b106961a78886833f14e405a418f822622720c6c00b0541062e189878c829302cc0a4415380fa025a0a4c07d060d04ee005870e825f121c08e411f89aa04fa087c18b021d02361b3808c81f307c4137821d03e20acc176828901f223c40b88cbf0e1d02be13182d3015d01e605d8087001624742b48d010a7234140c682c1057623ec03c80011a3a13240fc411588da082a067c4e7008a2284065cd1500d502d626984ec81272dcc1568b748113030c15a81a880ff13dc3f140778ba617442e7880880cf002c04b8133017a02940338b490541015e27284790e66164436f8cfb034a08a43a14035848e0352019c0a906361e7a006c28b0e55002e03f800b0236056405a80770459002e006800b00fe1b3401980c90d9a30742da85ac80671b34340400d801a00e4019400d816a1b34006831f00162ccc37c4033801a002c16e400d816a1b34006813b006a02d4366800d02760474082800b027205ec33c828701d60b3c1e7814b0126042466b81f719890036045811d010e041436680b500fe04542248697108e23b41e780cb001a11943668018801b12cc23087290eb234ac006818f1bd6070c626829c801700cc366879f00fe1b340f385e30c6612940ac805700e2002c08f81470b51015e0a485a880670474366852d006601fc2f181e70c66056405a8057019e207440b881b054a04bc2b28313056202243c6412f849e058448d8722819f1b34296803300fe079c2f18159016a1e243cb87850f2a0b2c24c872f0ea61d8434386850ade181412681c680af021c00082c104e604bc17f805680ff054c1bf877f016a1e2403f8797110a07443b2877d0eaa155c1de879480ff1dfc16482e1016a1e241b881530d9a0eac0d6879304be067c3ca8475054a09e4171878b0dee1c543aa86fd11321e042e5860d019e01fa0cfc1530d9a155c2d981cb033e2b0c3c681a701ca194c28141ad801e1e7a0ccc9670ef901de05a87890ed211dc1b883ab0aae01dc6ea8b1481130bcc0444153816a1b3408e876903de1eca052c36f014a133a0a7c4bb17ba186a09ecbd70d0104b60d6832e823f033408f406f80de187a079c0f3106d043636680bb012e043462d41198c96)))) (q (q (ReplayFast.packedGroup 6 0x196c25986010cde006c3ce800b079201f406684110716119200ec02300160f24066807d012e006400d80c908220e2400e8464805b0f2405240238046033413a879d099a147c250826d0cb206ac0168127029607ec66b801a805b05e4016402384da008a016c01b1aea1a02013c34706ea0da2011c0e50035008600b80f7002e005411e80270046005401080150036005c0b0878d0dd2101c06f84370b3e2d6428a8cd2804f2ee4203878c8047005400b817301ee08f4010c32d0f19005600a802b00360d6402c835506b6005c07b80210cfa15e454c8d41049216dc129402180360d5400a801701ee2e0c1ac835b005605a40ae8b3116a2009c1388b931706130c00d801707ba0bdc2bc86ff0d5e2e6a00ac02b00360d641aa835b002a006c00b878d0af2008a00ac16d02c2006c1aa835910ce005c015801517522d6c5b98b47009a00b200ac16d02c2006c1aa835910ce00ac1ad8037006600545a7809f14e5005600b804d002a09f453a802109ce005c01e8b7919060a9c37f80930b22067c0f18cd2802b027c3a0801514ca192454340378036005c5b38b551676167c02684e7098a11e4399859119ca35245d78649155100ce0b6816100360d541ac8867002e03c4015803315822d3c58e859f05361e443c6837d009e037c21b841904ca1f42019c16d00360d541ac88670056005c0268033164a066c00a8649169900ce2738017009a006c013803d005a17fc5bc8113043203544a983dd03260e02016c02503c100ae00b801b06b20d6c1aa803f02920c1c043802d005618fc0408111062e03dc078843d0c9600dc019828f023100ce06a80d3091a379c0198379178900de407887510e500ce086817302da084c13287f70b2a23744a3856a805b2f045d6804501a60774542402b80360d641838087029200fc18b835b002e00ac5e0804506f2034c07b810d009e2a145c987a102e605b4109802c8057006c1ac8307010e02040888149007e0c5c201835506b6006c00b80f701e200ac1548ad3159a05840b6837915822afc027828f09ce009c01e8ad680570354069802b17522e0c53e837902e605b410982730f420434016c8dd0b2900ae261802b114211cc273859706f22e340b08b5a80571cd439c8c050e42109c1f2802b178a2e3432a8de680570de463b804f14f2379c544402388122f3200dc037005a008c00d8017006605cc0b6802b0bfe0af43a880591a4e011402080f114d501160788ad4808301046d18c370e6a01141a18bae808b13842cd84430a1901061a18b3a805700ac45b82bc8073005c07b82a8806f006c0bc8032805b008c00d802d02ee05c40b28179006e348402c8053007234840298059176a2ea45a38b7316b62ab42c98193032a063c541403980722e8c1d08aa880730ca42b24037803600b40bc8023002e0a44200807301de2b3c1948acc805b006c01182a100b201c46908d27005a00dc1488d6302e6058443d40378046005c00d82a100b2348401880ef006e0cfc5c18d6302e616dc12a8790806f008c00d82a100b234841578d6302e62f1c2db8b750b3a1e42018cacd067e2b52011c01b0722008c11e879e80470e7400dc01b003f0be4392806b003e2f041a58a60803f0d3c1a48a5e803b22441a78a028037006c0648017025600e407a876b0c59006e00d83110d0204ac01c81fb047e1e7a00dc017003600740038c32803b002c00e868100fe04f4066812b0152195c210827308d900761c98b32803703d452d4017928624fc00b8b0700160024059801b1616007458284f7186601fc2008bd7000e28d406681c111fa0d140fd8b00803b005c58380090166007419c8a34803b006c5858017160e0024059837d02ee05c40b28af315ca2bac1958b0108de00bc5388d5f003e2a5a00dc017160e00240598343066e0d3c5808b05072228d2004c017160e008c0048a3506be2c0400e8b0b06b22c14272801b15621bcc602873518fe002451a801d1616005c583802306be2c0407e8aff0de61bfc6458359160a139421b831500a20584575401b801228d4015801b15ca008c00b8b0706b22c141af8b01003a2c2c0188651087a2bfc0b0817315d62bcc02881e08063009c27284c318fe1d3c39a8205180a045417b8025885a1e3200dc01d1616008c00b8b07001228d41ac8b0509ca0d7c580801b161e05b457f865101fa2ac410d815718fe2bac20c87350e6601445388c0519161b4c21683148037002451a801d1616008c00b8b0706b22c14272835f1602192c00d8d5d1561006e00e8b0b0c96008c00b8b07001228d41ac8b0509ca0d7c580815702d200f45758af30042012401b400980d204ac00e8b0b002e2c1c0348009160a011c1b5802302462c3c0128ae50036032c3a24025803a2c2c00b8b0700d200241b58123161e2c143a2801d1616005c583806900120dac0a08b05127e250c399859101fe2bfc0b3815515e62bac0458e510dba332c586825d152d008e00e8b0b06860cdc1a78b01160a187451a401d802e2c1c005801d06c60f2200ec01d02ea02a200ec017160e002c1e48af300462c3451a8017160e0d74580801d0152058c3dd8aea804728d400b8b0706ba2c0400e8357160a02a407f816f0eda2c440b1819f00e9005e0128379008214bc1d58023160201040928b0b002e2c1410580570b2e04341cf83a1161a) (q (ReplayFast.packedGroup 6 0x8e00880050322004c67a801f03ce14bc0058087060e2a6c59b802303090056008800b000a021c1838013032214bc2ab8555061e0b143cc80150271007e008800b003e021c04b401f823a0014297810d001607c400f8307004e0c5c02b401f802200140f8852f027600c40098191001a03943d1826904c6259c4288add0ada05f42d882810486018427f80e30a8a00ac00f8011002603944b38269000a14bc0f8826302fa090c4288191001a00c42b6813b09fe018414080e30a8a043413f403180260014115811d03e20ae442880e48057004400281910a5e00343d08121045d00a6002852f00de035a011c0050a5e060c107821504de2ada00fc011000a0644297800d15162a14323864114f21cb454440138022008c005809700260014297801f0082009c08f84fd0f71009e002852f001604c2011c0110976002c04b8005002614bc02c4013800a05241158013004612dc1bd8011001600140928421004617141838451089e08f418b822b029214bc0868057115e176c0d5402380260014005823d062e0524115852f097e007c0208553005600ca009c01100160014297804903e206aa002c0110266002c02f8005007e007c0098323008e09a416981fd1b21004e005805f000a00fc023805f0016001401f818b04d21592002c02300be046c00987f30eea012c00280350fe9007e0f8805e8027007c009800b05b200a200fc0130a3635a4005801e80270f74013888300260f7401385330062081c02e8011001606ec032802707ba003400585f91ad20a82032c031018a031c00980270136081c1ee8533001a002c03281ed0aae08943a5807705e22e9a032c3dd001600c41038013004e026c29983eb0afe091407c811c8063004c1ee80270a6600340058555031a35a42fc803107d20342018c03100bb002c569402787ba009c6cc805d183a0bac02fc0130239009e005802680bb002c2654059817a040a02bc00b0b29011e004804680a7079c42d405180160eca01dc1590075013e2d383088093002c3fb4043817a38f2020c00b0b6d00e629282da806b00440868c7b0472149403340238022002c0dd40218f0a00661658796801b0044099800c80270044043800b012d0036008800b009e00740de852d003601043318d3d0579002613a801102360084006800901ca335c00981c5123e00440e281bd017a00640fa86770e02231c2fe4013802200340de800b00420024072801307910026008800d037a006c004823f06b202a2004c01100360714010878d0ca60022009c1e9120e0a0a006c0210046013c021866318ea00e401a82d503ca20e400687130d82089c3a484b5002500d600880430cc600e4010802318ce0a640e2804f1aa2060445e80e5020e188401a85690cde020415c80da806b004402186630072008401180e50c42013c6a881c518ce060445e80350cca06d42128a14807300e401ac0430cc6199401180210236035410d88390f6e07ac0088035038a013c2b440438a62008e08d8023125a008460c801a8047008400d891f0ced008600880210c4a198c600862b002200843128663180202bc294865f0046057c4f18601029e2742011c011004218943318c01015e14a4485865f05a608843008083037500860088021002e008c027879e8047259c0118569006b046c4ee8034804700e4010c023009e10bc0a280430f1a02b408d84ef0041008e6b98022808707940a38708804719dc3d1811b01b205ac051402184ce004420181bd04ea008c4ee8020804702f4072816b01b220144108d7306be19d2010c01101ba08b400bc1c500350046066878d0022114c045811b002e1da421a8095085a1e2c4ee890305f6120c3ca4017886e1e4a008c011019a0e5a008c0110f2500560a88cc28023033402180530022005c0108043002a022c00e805d0045010e0108011019a010c5a4813706b215e433140438042005c00886070cca03b41fb808b06dd008600b8011019a1154225845309ee10045eb8353064a013c1ab83f900c6196402f854318fa0de200ac015019a014a00bc0cd04e100460458011019a1e340108011019a1e340218017080e17da021c011002e03dc0214011823a022c0088051019a14c43d1836500ae012459e405780220144066853101ca09b43324049819a012400880510a620d9417e80e504da033454d866318ea1e9402b85490c01015e108817a8093004402880cd01ca1e8c02b80490a62133a024c0b300922cf432d823b0cc9015e008805101160d9a028c0cd0f4635cc028808b011901460fd86fb0099004604580511c62033407287a308b2114c027805715362084298826d1226080400880b70602198c12087a500b20b042b44059827221e404e4057819a03941188e3108a60f34225805707fa022c1b683730ced015e06680e504da14c40ec405384da0392010c4cf004221a2028c0cd1ae6007a026c01d0cc901261ae8c62808f1e34023843701e5011e0728016807b039401e878c808b021c08285c9191d010600e8c63081a199201ec653002d00ce0058cbf0b4e085a011c01d009e0de4468801d009e0de4011878d002a21a2011c01d009e008c0a48378804708f400a88d0803b008c00e8033006f0af4074801a8067007401186f8803b00746e0801a803b033413a81ab019a053c1398275004600741798dd11ad2) (ReplayFast.packedGroup 5 0xec00e80a703e62132003c003060a321c00b4003802e002c011801505c2007c6e08029002600ac01780030366001405381f3046d000e00280110ce201f426881fb164200ec1868007014e07cc0018d950c5100be002826080570044002801505c2008c005801f1b8200a4009867100fa133c0d2836b0712119405c826107b5004e008867100fa0a640098005018614a427a8145003a06dc05381f3071a08da014c005003e3704011802901d20af4061814507c500a600f8dc1004600ac01480e9057900ae0a2891e8053001401182b507e60f8a00fc0050016008c00a82e10f22003c3be81d7003e00a402a8071005e00ac0448005002a002c01182e10366088a015c0050f2200540058023001e1df40eb82e1018618bc19385cd02e617ea014c00500220054170802300161e44007877d03ae007c338807d0052030c20980138026133a014c0050046003c01482b50df100a600886890045007e00280110ce201f463380631aea10441908d1705261a0c34881f3051a249408784650712016a005c023003e002c00dc01718ce018c68b81a88017007c011867100fa006c0d1800f001600a4008807d057a01340d281a68017006c005801f00560af4125804c8057008c00f80298a52153402781da80370044002801f0046143c00f86f90036002c00f88828037007c15e400b8036007c0058023009e06a200dc00b003e006c00e8662803700541708023003e002c16880110212338429b83211a2e0a54097400b800a007c011800b005214240618039036e005400f85610035002e00f8de318ce002a014c01f004f00dc37c4023804e008a00bc011002d009e3cb8005004e00543c8802b079600143be800109de00a412d8780805700543d3877d000a0f2c3c840298f020a7c3914027803e0c62011cd390029007e00881c4803700143c887950efe15d414b85a4802b1e140048793072e0524221401386d606946ca400d887a1e2a005c14900350016008801f002a20e4011800503ce0144297804900260434006800b023a074c0bd80e50202011415f40158022001400981910a5e0434006800b002a00a408e80e5029208ac183856d004e106c16f827e8053005408e801f028e00140f3852f04d2259c0be40158022008c00f800503ce004c0c8852f001a002c043801500020c1c2b680e50f4610bc0a3860f0dde039c0bf8ccd0272015407180530f31008e008801f03ce004c00281910162008c01481470bd1008e0088013016200140c88cf5003e079c028852f0082002c119831d004609940728149060e00cc04389b48047004400980b1003e079c00281910a5e008c05189b50269))) (q (q (ReplayFast.packedGroup 4 0x3c01e4007800a00043c880030f12001c46586bf0ebe0ef43fe86b70dee0a8c0cb858f0f521f4c0a2814d10020b3447040078ed200440098795059600143c880030f120ef43af869f054a0adc1d2889f0efa001c104401180021e5400882c70f0605143c94011800a000417080030f121e4415283bd0ebe1a7c00a8145056e0b943be80110f610056002879100061e241de875f0d3e0a9404382e105ca0b8c36884b1039e17343d781a3001e01e40c44013800a000c3c4879110020ef43af869f0032004c0eb81d50f561efc0a688e88027000c1d2878880030004006401180060532000c3970022000400183cf0026005420e86310f050056002831709ee0bcc016401385c21e74002800304b20b84008866f079e02f43ce811d08ca0b1429d8a8c80030b8421b878d0026003400a822904be0044002801705860f3c040863f0bea07242ae811d04ee00042f0853d09de2e5200bc01105860f3c04087ef04f612ec29e850a802b00440028003086e1e3400683cf002619bc0408d39020a119429d80430acd004e00187890e0a1e52005c76f00021eb2003c003029a1e0a001c011038a008c0d68003000e1e7c00283cf05e604b2003c01102a60054170879d0022000c18180230ce21c04003800b0036009a005c005002a002c17080230112) (ReplayFast.packedGroup 3 0x38400980bf0f2a0e543b44013800a000c3c487910f2a11d40ff8e150eb61c5c3fd82ef07fd0046005811b01c2001c2f980050016003e08d80030f121e44007877d010a1da2007c00b05660b5c00781eb05d9003e137800b80021e12003c00100121f7c0a2801080030b840038001030e002c3c5400180021e4a005c00b05c200843cb8005000e00043c887b50ece1a7c3768793048e1e02005c0010f26003c012400785c221843b480070f2a1e2c0008793000a1e440018789077a1d7c34f8475054a0b8444f84b1002600540a280210dda2f64005879a802b000c3c483bd0ebe1a7c152889f0f05004e24a87828023)) (q (ReplayFast.packedGroup 1 0x1400187890f2202140cc400980121e4c0a185cb00061e2423b8783041a1e042fa800c800f1e5c002800b001e0014008800b01c2000c0038dc50236) (ReplayFast.packedGroup 0 0x21e14001811b000e19fc11687690012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23334 : (runProg 6 (evenMask 217) (s23334,get4 s23334 0) p23334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have u39 := (R (R (R (R (R Z4776 u8 8) u15 15) u72 72) u79 79) u103 103)
  have good : Claims4 f s23334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4903 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1299 93),Z6668,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2188 u108 108),Z2997⟩,⟨⟨Z255,Z5978,Z255,Z255⟩,⟨(R u93 Z1485 93),Z7013,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2359 109),(R Z3232 u64 64)⟩,⟨⟨Z618,Z6190,Z618,Z618⟩,⟨Z1752,(R (R Z7361 u64 64) u128 128),Z1752,Z1752⟩,(R u113 Z2615 113),Z3633⟩,⟨⟨(R u84 Z1039 84),(R (R Z6448 u64 64) u128 128),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1945 u54 54),Z7691,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2818,(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5231 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,Z6752,Z1356,Z1356⟩,(R Z2238 u108 108),Z3033⟩,⟨⟨Z298,Z6050,Z298,Z298⟩,⟨(R u29 Z1502 29),(R (R Z7094 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2433 u79 79) u103 103),Z3351⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z6248,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7509,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2665,Z3729⟩,⟨⟨(R u118 Z1140 118),Z6494,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u39 Z1984 39),Z7738,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R Z2861 u54 54) u64 64),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5507,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1405,Z6821,Z1405,Z1405⟩,(R u44 (R u12 Z2261 12) 44),Z3054⟩,⟨⟨Z466,(R (R Z6098 u64 64) u128 128),Z466,Z466⟩,⟨(R u93 Z1534 93),(R (R Z7226 u64 64) u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3488⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z6291 u64 64) u128 128),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1831,Z7536,Z1831,Z1831⟩,(R u113 Z2720 113),Z3823⟩,⟨⟨Z1194,Z6538,Z1194,Z1194⟩,⟨Z2067,(R (R Z7807 u64 64) u128 128),Z2067,Z2067⟩,(R u113 Z2928 113),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5666,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1435 u20 20),(R (R Z6873 u64 64) u128 128),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u109 Z2325 109),(R Z3102 u108 108)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6146,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1606,Z7311,Z1606,Z1606⟩,(R u49 Z2576 49),Z3546⟩,⟨⟨(R u84 Z1023 84),Z6408,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1860,Z7643,Z1860,Z1860⟩,(R u118 Z2780 118),Z3880⟩,⟨⟨Z1229,Z6592,Z1229,Z1229⟩,Z2144,Z2978,(R (R Z4859 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1322,Z6692,Z1322,Z1322⟩,(R u44 Z2199 44),Z3006⟩,⟨⟨(R Z270 u8 8),Z5998,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1489 93),(R (R Z7035 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2363 109),(R Z3258 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6202,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u97 97),Z7386,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2628,Z3641⟩,⟨⟨(R u93 Z1070 93),Z6458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,(R (R Z7704 u64 64) u128 128),Z1951,Z1951⟩,Z2831,(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5255 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,Z6767,Z1360,Z1360⟩,(R u44 Z2243 44),Z3038⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6064,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1506 29),(R (R Z7136 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u80 Z2476 80),Z3359⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6258,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1819,Z7513,Z1819,Z1819⟩,(R u84 Z2669 84),Z3758⟩,⟨⟨Z1154,Z6502,Z1154,Z1154⟩,⟨(R u39 Z2001 39),(R (R Z7747 u64 64) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u118 Z2869 118),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1410,Z6833,Z1410,Z1410⟩,(R u45 Z2312 45),(R u44 Z3062 44)⟩,⟨⟨Z478,Z6114,Z478,Z478⟩,⟨(R u29 Z1555 29),Z7244,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2531 49),Z3495⟩,⟨⟨(R u84 Z968 84),Z6358,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1835 44),Z7555,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u118 Z2768 118),Z3854⟩,⟨⟨Z1198,Z6558,Z1198,Z1198⟩,⟨(R (R Z2079 u72 72) u103 103),Z7840,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2942,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5752,Z141,Z141⟩,⟨(R u84 Z1444 84),Z6909,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2330 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6158,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u80 Z1644 80),Z7322,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2587 49),Z3574⟩,⟨⟨(R u84 Z1027 84),Z6416,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1867,Z7652,Z1867,Z1867⟩,(R u118 Z2784 118),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1236,(R (R Z6600 u64 64) u128 128),Z1236,Z1236⟩,(R u44 Z2152 44),Z2985,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5175,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1344,(R (R Z6700 u64 64) u128 128),Z1344,Z1344⟩,Z2230,Z3018⟩,⟨⟨Z290,(R (R Z6026 u64 64) u128 128),Z290,Z290⟩,⟨(R u93 Z1493 93),Z7059,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3263⟩,⟨⟨(R Z695 u16 16),Z6222,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1765,(R (R Z7397 u64 64) u128 128),Z1765,Z1765⟩,(R Z2652 u20 20),Z3649⟩,⟨⟨(R Z1091 u81 81),Z6470,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u118 Z1960 118),Z7721,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2837 u103 103),(R (R (R (R Z4780 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5275 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1383,Z6776,Z1383,Z1383⟩,(R u44 (R u12 Z2249 12) 44),Z3045⟩,⟨⟨(R u65 Z434 65),Z6072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1510 29),(R (R Z7187 u64 64) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3382⟩,⟨⟨(R u84 Z921 84),Z6272,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u44 Z1823 44),(R (R Z7521 u64 64) u128 128),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2674 84),Z3773⟩,⟨⟨Z1165,Z6518,Z1165,Z1165⟩,⟨(R u39 Z2033 39),Z7770,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u118 Z2878 118),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5555,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1414,Z6840,Z1414,Z1414⟩,(R u109 Z2317 109),(R u44 Z3072 44)⟩,⟨⟨(R Z506 u76 76),Z6124,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1568 29),Z7269,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2551 113),Z3501⟩,⟨⟨Z980,Z6378,Z980,Z980⟩,⟨Z1845,(R (R Z7587 u64 64) u128 128),Z1845,Z1845⟩,(R u118 Z2772 118),Z3868⟩,⟨⟨Z1203,(R (R Z6566 u64 64) u128 128),Z1203,Z1203⟩,(R u109 Z2115 109),Z2959,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5778,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1452,(R (R Z6931 u64 64) u128 128),Z1452,Z1452⟩,(R u45 Z2335 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z6166 u64 64) u128 128),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1723,Z7341,Z1723,Z1723⟩,(R u49 Z2591 49),Z3594⟩,⟨⟨(R u84 Z1031 84),Z6428,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7661,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u39 Z2795 39),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u84 Z1245 84),Z6620,(R u84 Z1245 84),(R u84 Z1245 84)⟩,Z2172,Z2989,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5219 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1349,(R (R Z6710 u64 64) u128 128),Z1349,Z1349⟩,Z2234,Z3029⟩,⟨⟨(R Z294 u72 72),Z6034,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1497 93),Z7082,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3328⟩,⟨⟨Z722,Z6238,Z722,Z722⟩,⟨Z1800,Z7498,Z1800,Z1800⟩,Z2660,Z3680⟩,⟨⟨(R u118 Z1128 118),Z6484,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1967 118),(R (R Z7731 u64 64) u128 128),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2846,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5309 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,(R (R Z6817 u64 64) u128 128),Z1395,Z1395⟩,(R u44 (R u12 Z2255 12) 44),Z3049⟩,⟨⟨(R u65 Z447 65),Z6090,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1530 93),Z7206,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2511 113),Z3454⟩,⟨⟨(R Z934 u81 81),Z6284,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u44 Z1827 44),Z7529,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u118 (R u113 Z2708 113) 118),Z3797⟩,⟨⟨Z1184,(R (R Z6530 u64 64) u128 128),Z1184,Z1184⟩,⟨Z2041,(R (R Z7786 u64 64) u128 128),Z2041,Z2041⟩,Z2893,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5611,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u12 Z1423 12),Z6850,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u109 Z2321 109),Z3093⟩,⟨⟨Z510,Z6132,Z510,Z510⟩,⟨(R u93 Z1590 93),(R (R Z7292 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2556 113),Z3527⟩,⟨⟨(R u84 Z1019 84),(R (R Z6398 u64 64) u128 128),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1851,(R (R Z7604 u64 64) u128 128),Z1851,Z1851⟩,(R u118 Z2776 118),Z3876⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z6578,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u109 Z2128 109),Z2970,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5954,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1473 29),(R (R Z6991 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2339 45),(R Z3181 u64 64)⟩,⟨⟨(R u12 Z579 12),Z6182,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1737 u33 33),Z7345,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2605 113),Z3617⟩,⟨⟨(R u84 Z1035 84),Z6440,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1917 109),(R (R Z7686 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u39 Z2804 39),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6658,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2183 u108 108),Z2993,(R (R Z4895 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5063 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1304 u81 81),(R (R Z6670 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2189,Z2998⟩,⟨⟨Z256,Z5986,Z256,Z256⟩,⟨(R u93 Z1486 93),(R (R Z7015 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2360 109),(R Z3233 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6194,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1755,Z7364,Z1755,Z1755⟩,(R u113 Z2616 113),Z3635⟩,⟨⟨(R u84 Z1040 84),Z6452,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1946,(R (R Z7696 u64 64) u128 128),Z1946,Z1946⟩,Z2820,(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5234 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,Z6760,Z1357,Z1357⟩,(R Z2239 u108 108),Z3034⟩,⟨⟨(R Z299 u72 72),Z6054,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1503 29),(R (R Z7106 u64 64) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2435,Z3352⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z6252,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R Z1815 u97 97),Z7510,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2666,Z3733⟩,⟨⟨Z1142,Z6496,Z1142,Z1142⟩,⟨(R u39 Z1987 39),(R (R Z7740 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2863 u54 54),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5522,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1406,Z6823,Z1406,Z1406⟩,(R u44 (R u12 Z2262 12) 44),(R u44 Z3055 44)⟩,⟨⟨(R u12 Z471 12),Z6102,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1535 93),Z7227,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2525 49),Z3489⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6292 u64 64) u128 128),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u44 Z1832 44),Z7537,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u118 Z2762 118),Z3829⟩,⟨⟨Z1195,Z6546,Z1195,Z1195⟩,⟨Z2068,(R (R Z7814 u64 64) u128 128),Z2068,Z2068⟩,(R u113 Z2933 113),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5671,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1440,(R (R Z6882 u64 64) u128 128),Z1440,Z1440⟩,(R u109 Z2326 109),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6148,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7318,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2577 49),Z3547⟩,⟨⟨(R u84 Z1024 84),Z6410,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1863,Z7646,Z1863,Z1863⟩,(R u118 Z2781 118),Z3881⟩,⟨⟨Z1231,Z6594,Z1231,Z1231⟩,(R u44 Z2147 44),Z2979,(R (R Z4861 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5125,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,Z6694,Z1327,Z1327⟩,Z2203,Z3009⟩,⟨⟨Z281,Z6006,Z281,Z281⟩,⟨(R u93 Z1490 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2364 109),(R Z3259 u128 128)⟩,⟨⟨Z671,Z6210,Z671,Z671⟩,⟨(R Z1761 u97 97),(R (R Z7387 u64 64) u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2649,Z3642⟩,⟨⟨(R u93 Z1076 93),Z6460,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u118 Z1953 118),Z7706,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z2834 u103 103),(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5257 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1368,Z6771,Z1368,Z1368⟩,(R u44 Z2245 44),Z3042⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6066,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1507 29),Z7143,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2482 u108 108) u128 128),Z3373⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6260,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u44 Z1820 44),Z7516,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2671,Z3759⟩,⟨⟨Z1155,Z6504,Z1155,Z1155⟩,⟨Z2030,Z7756,Z2030,Z2030⟩,(R u118 Z2870 118),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1411,Z6835,Z1411,Z1411⟩,(R u109 Z2313 109),(R u44 Z3066 44)⟩,⟨⟨Z492,Z6118,Z492,Z492⟩,⟨(R u29 Z1557 29),(R (R Z7247 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2532 49),Z3496⟩,⟨⟨(R u84 Z969 84),Z6362,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1836 44),(R (R Z7556 u64 64) u128 128),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u118 Z2769 118),Z3855⟩,⟨⟨Z1199,Z6560,Z1199,Z1199⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7841 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2946,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5768,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1446,(R (R Z6916 u64 64) u128 128),Z1446,Z1446⟩,(R u45 Z2331 45),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z564 u79 79),Z6160,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u80 Z1649 80),(R (R Z7331 u64 64) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u49 Z2588 49),Z3585⟩,⟨⟨(R u84 Z1028 84),Z6418,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1868 u108 108),Z7654,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u118 Z2785 118),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u84 Z1238 84),Z6606,(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2156,Z2986,(R (R Z4872 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5176,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1345,Z6704,Z1345,Z1345⟩,Z2231,Z3023⟩,⟨⟨Z291,(R (R Z6028 u64 64) u128 128),Z291,Z291⟩,⟨(R u93 Z1494 93),Z7062,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2385 45),Z3318⟩,⟨⟨(R u80 Z708 80),Z6226,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u39 Z1770 39),Z7490,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2653 u20 20),Z3651⟩,⟨⟨Z1095,Z6472,Z1095,Z1095⟩,⟨(R u118 Z1962 118),(R (R Z7722 u64 64) u128 128),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2838 u103 103),(R (R (R (R Z4781 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5295 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,Z6777,Z1384,Z1384⟩,(R u44 Z2250 44),Z3046⟩,⟨⟨(R u65 Z440 65),Z6078,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),Z7202,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2506 113),Z3385⟩,⟨⟨(R u84 Z922 84),Z6278,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1824,Z7522,Z1824,Z1824⟩,Z2675,Z3793⟩,⟨⟨Z1167,Z6520,Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z7773,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u118 Z2882 118),(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5587,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u12 Z1416 12),Z6842,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2318 109),Z3080⟩,⟨⟨(R Z507 u76 76),Z6126,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z7271 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u118 (R u113 Z2553 113) 118),Z3503⟩,⟨⟨(R Z988 u81 81),Z6386,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1847,Z7595,Z1847,Z1847⟩,(R u118 Z2773 118),Z3873⟩,⟨⟨Z1205,(R (R Z6568 u64 64) u128 128),Z1205,Z1205⟩,(R u109 Z2116 109),Z2962,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1454 84),(R (R Z6970 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u45 Z2336 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z573 12),(R (R Z6168 u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1734 u33 33),(R (R Z7342 u64 64) u128 128),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2602 113),Z3613⟩,⟨⟨(R u84 Z1032 84),Z6434,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u45 Z1879 45),(R (R Z7666 u64 64) u128 128),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2796,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z1251 u72 72),Z6624,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2179,Z2990,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5220 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R (R Z6712 u64 64) u128 128),Z1353,Z1353⟩,Z2235,Z3030⟩,⟨⟨(R Z295 u72 72),Z6038,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1498 93),Z7085,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2409 109),Z3335⟩,⟨⟨(R u80 Z819 80),Z6242,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1801,Z7499,Z1801,Z1801⟩,(R u84 Z2661 84),Z3690⟩,⟨⟨(R u118 Z1131 118),Z6488,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1969 118),(R (R Z7732 u64 64) u128 128),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2847,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5310 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1396,Z6818,Z1396,Z1396⟩,(R u44 (R u12 Z2257 12) 44),Z3050⟩,⟨⟨(R u65 Z452 65),Z6092,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1531 93),Z7209,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2512 113),Z3455⟩,⟨⟨Z936,Z6288,Z936,Z936⟩,⟨Z1828,(R (R Z7530 u64 64) u128 128),Z1828,Z1828⟩,(R u118 (R u113 Z2713 113) 118),Z3799⟩,⟨⟨Z1191,(R (R Z6532 u64 64) u128 128),Z1191,Z1191⟩,⟨Z2044,(R (R Z7795 u64 64) u128 128),Z2044,Z2044⟩,(R u49 Z2895 49),(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u12 Z1425 12),(R (R Z6855 u64 64) u128 128),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 Z2322 109),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z511 u76 76),Z6134,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1592 93),Z7307,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2557 113),Z3531⟩,⟨⟨(R u84 Z1020 84),(R (R Z6400 u64 64) u128 128),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1854,(R (R Z7611 u64 64) u128 128),Z1854,Z1854⟩,(R u118 Z2777 118),Z3877⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z6580,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R Z2133 u97 97),Z2973,(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5958,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1474 29),Z6993,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2356 109),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z6184,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1749,Z7347,Z1749,Z1749⟩,(R u113 Z2612 113),Z3619⟩,⟨⟨(R u84 Z1036 84),Z6442,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7687 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u39 Z2807 39),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),Z6660,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2184 u108 108),Z2994,(R (R Z4899 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5118,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1307,(R (R Z6672 u64 64) u128 128),Z1307,Z1307⟩,(R u44 Z2197 44),Z2999⟩,⟨⟨Z267,Z5990,Z267,Z267⟩,⟨(R u93 Z1487 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2361 109),(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6198,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1756,(R (R Z7369 u64 64) u128 128),Z1756,Z1756⟩,(R u113 Z2617 113),Z3637⟩,⟨⟨(R u84 Z1041 84),Z6454,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1948 u54 54),Z7697,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2822,(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5248 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,(R (R Z6763 u64 64) u128 128),Z1358,Z1358⟩,(R Z2240 u108 108),Z3035⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z6058,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1504 29),(R (R Z7117 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2459 u16 16) u64 64),Z3353⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z6254,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7511 u64 64) u128 128),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u84 Z2667 84),Z3738⟩,⟨⟨Z1148,Z6498,Z1148,Z1148⟩,⟨(R u39 Z1996 39),Z7742,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2865 u64 64),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5526,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,Z6829,Z1407,Z1407⟩,(R u44 Z2263 44),(R u44 Z3060 44)⟩,⟨⟨(R u12 Z472 12),Z6106,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1536 93),(R (R Z7237 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2526 49),Z3491⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6350,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u44 Z1833 44),(R (R Z7538 u64 64) u128 128),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u118 Z2763 118),Z3830⟩,⟨⟨Z1196,Z6554,Z1196,Z1196⟩,⟨Z2070,(R (R Z7816 u64 64) u128 128),Z2070,Z2070⟩,(R u113 Z2934 113),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5695,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1441 84),(R (R Z6900 u64 64) u128 128),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2328 109),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6154,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7319 u64 64) u128 128),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2578 49),Z3550⟩,⟨⟨(R u84 Z1025 84),Z6412,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1865 u108 108),Z7648,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u118 Z2782 118),Z3882⟩,⟨⟨(R u84 Z1232 84),Z6596,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u44 Z2150 44),Z2983,(R (R Z4862 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5148,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1330,Z6696,Z1330,Z1330⟩,Z2209,Z3012⟩,⟨⟨Z282,Z6014,Z282,Z282⟩,⟨(R u93 Z1491 93),Z7039,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2365 109),(R Z3260 u128 128)⟩,⟨⟨(R Z693 u16 16),Z6218,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1762 u97 97),(R (R Z7394 u64 64) u128 128),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2650 u20 20),Z3644⟩,⟨⟨(R u93 Z1077 93),Z6462,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,(R (R Z7711 u64 64) u128 128),Z1954,Z1954⟩,Z2835,(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5270 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,Z6773,Z1369,Z1369⟩,(R u44 (R u12 Z2246 12) 44),Z3043⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6068,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1508 29),(R (R Z7151 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3375⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6262,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1821,Z7519,Z1821,Z1821⟩,(R u84 Z2672 84),Z3765⟩,⟨⟨Z1158,Z6510,Z1158,Z1158⟩,⟨(R u39 Z2031 39),(R (R Z7758 u64 64) u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2872,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5547,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1412,(R (R Z6838 u64 64) u128 128),Z1412,Z1412⟩,(R u109 Z2314 109),Z3067⟩,⟨⟨Z503,Z6120,Z503,Z503⟩,⟨(R u29 Z1564 29),(R (R Z7256 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u118 (R u113 Z2549 113) 118),Z3498⟩,⟨⟨(R u84 Z970 84),Z6366,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,(R (R Z7563 u64 64) u128 128),Z1837,Z1837⟩,(R u118 Z2770 118),Z3861⟩,⟨⟨Z1200,Z6562,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R (R Z7842 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2949,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5776,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1448 84),Z6921,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u45 Z2332 45),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u12 Z567 12),Z6162,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1654 u128 128),Z7334,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u49 Z2589 49),Z3589⟩,⟨⟨(R u84 Z1029 84),Z6420,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1869 u108 108),Z7658,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u118 Z2786 118),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u84 Z1240 84),Z6614,(R u84 Z1240 84),(R u84 Z1240 84)⟩,Z2170,Z2987,(R (R Z4873 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5190,Z35,Z35⟩,⟨Z1347,(R (R Z6706 u64 64) u128 128),Z1347,Z1347⟩,Z2232,Z3026⟩,⟨⟨Z292,Z6030,Z292,Z292⟩,⟨(R u93 Z1495 93),Z7066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3319⟩,⟨⟨(R u80 Z709 80),Z6228,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1789 u33 33),Z7492,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2654 u20 20),Z3672⟩,⟨⟨Z1107,Z6478,Z1107,Z1107⟩,⟨Z1963,(R (R Z7729 u64 64) u128 128),Z1963,Z1963⟩,(R Z2839 u103 103),(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5299 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1385,(R (R Z6778 u64 64) u128 128),Z1385,Z1385⟩,(R u44 (R u12 Z2251 12) 44),Z3047⟩,⟨⟨(R u65 Z441 65),Z6086,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1528 93),Z7203,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2507 113),Z3451⟩,⟨⟨(R u84 Z923 84),Z6280,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1825,Z7525,Z1825,Z1825⟩,Z2681,Z3794⟩,⟨⟨Z1172,Z6522,Z1172,Z1172⟩,⟨(R u39 Z2036 39),(R (R Z7775 u64 64) u128 128),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2885,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1417,(R (R Z6847 u64 64) u128 128),Z1417,Z1417⟩,(R u109 Z2319 109),Z3082⟩,⟨⟨(R Z508 u76 76),Z6128,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z7282 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u118 (R u113 Z2554 113) 118),Z3505⟩,⟨⟨(R u84 Z1017 84),Z6390,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,(R (R Z7596 u64 64) u128 128),Z1848,Z1848⟩,(R u118 Z2774 118),Z3874⟩,⟨⟨Z1210,Z6570,Z1210,Z1210⟩,(R u109 Z2121 109),Z2965,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5907,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1457 84),(R (R Z6981 u64 64) u128 128),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u45 Z2337 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z6170,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1735 u33 33),Z7343,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2603 113),Z3614⟩,⟨⟨(R u84 Z1033 84),Z6436,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1905 109),(R (R Z7677 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u39 Z2797 39),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6626 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2180,Z2991,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5221 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,Z6732,Z1354,Z1354⟩,(R Z2236 u108 108),Z3031⟩,⟨⟨(R Z296 u72 72),Z6040,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1499 93),Z7092,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2411 109),Z3337⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z6244,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7500 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2662,Z3691⟩,⟨⟨(R u118 Z1137 118),(R (R Z6490 u64 64) u128 128),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1972,Z7733,Z1972,Z1972⟩,Z2850,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,(R (R Z5311 u15 15) u79 79),Z87,Z87⟩,⟨Z1400,Z6819,Z1400,Z1400⟩,(R u44 (R u12 Z2258 12) 44),Z3051⟩,⟨⟨Z455,Z6094,Z455,Z455⟩,⟨(R u93 Z1532 93),Z7213,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2515 113),Z3456⟩,⟨⟨Z953,(R (R Z6289 u64 64) u128 128),Z953,Z953⟩,⟨(R u44 Z1829 44),Z7533,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u118 (R u113 Z2714 113) 118),Z3800⟩,⟨⟨Z1192,Z6534,Z1192,Z1192⟩,⟨Z2047,(R (R Z7796 u64 64) u128 128),Z2047,Z2047⟩,(R u113 Z2921 113),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5652,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u12 Z1429 12),Z6857,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u109 Z2323 109),(R Z3100 u128 128)⟩,⟨⟨Z512,Z6136,Z512,Z512⟩,⟨(R u93 Z1594 93),Z7308,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2558 113),Z3540⟩,⟨⟨(R u84 Z1021 84),Z6402,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1856,(R (R Z7629 u64 64) u128 128),Z1856,Z1856⟩,(R u118 Z2778 118),Z3878⟩,⟨⟨(R (R Z1227 u8 8) u20 20),Z6586,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,Z2136,Z2975,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,Z5962,Z244,Z244⟩,⟨(R u29 Z1483 29),(R (R Z7000 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2357 109),(R Z3207 u128 128)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z6186,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1750,Z7351,Z1750,Z1750⟩,(R u113 Z2613 113),Z3620⟩,⟨⟨(R u84 Z1037 84),Z6444,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1924,Z7688,Z1924,Z1924⟩,Z2815,(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1292 93),Z6662,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2185 u108 108),Z2995,(R (R Z4901 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5120,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,Z6690,Z1321,Z1321⟩,(R u44 Z2198 44),Z3005⟩,⟨⟨(R Z268 u8 8),Z5994,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1488 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2362 109),(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6200,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u97 97),(R (R Z7376 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2626,Z3639⟩,⟨⟨(R u29 Z1044 29),Z6456,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1949 u54 54),Z7703,(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z2828,(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5254 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,Z6766,Z1359,Z1359⟩,Z2241,Z3037⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6062,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1505 29),(R (R Z7127 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u80 Z2470 80),Z3357⟩,⟨⟨Z883,Z6256,Z883,Z883⟩,⟨Z1818,Z7512,Z1818,Z1818⟩,Z2668,Z3756⟩,⟨⟨Z1149,Z6500,Z1149,Z1149⟩,⟨(R u39 Z1998 39),Z7745,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u118 Z2867 118),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5527,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1408,Z6831,Z1408,Z1408⟩,(R u45 Z2297 45),Z3061⟩,⟨⟨(R u12 Z475 12),Z6108,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1554 29),Z7240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2530 49),Z3493⟩,⟨⟨(R u84 Z967 84),Z6354,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R (R Z7545 u64 64) u128 128),Z1834,Z1834⟩,(R u118 Z2764 118),Z3847⟩,⟨⟨Z1197,Z6556,Z1197,Z1197⟩,⟨Z2073,(R (R Z7839 u64 64) u128 128),Z2073,Z2073⟩,(R u113 Z2939 113),(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5751,Z139,Z139⟩,⟨Z1443,Z6907,Z1443,Z1443⟩,Z2329,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z562 u76 76),Z6156,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1638 80),Z7320,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2579 49),Z3566⟩,⟨⟨(R u84 Z1026 84),Z6414,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1866 u108 108),(R (R Z7651 u64 64) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u118 Z2783 118),Z3886⟩,⟨⟨(R u84 Z1234 84),(R (R Z6598 u64 64) u128 128),(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u44 Z2151 44),Z2984,(R (R Z4864 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,(R (R Z6698 u64 64) u128 128),Z1335,Z1335⟩,Z2229,Z3017⟩,⟨⟨Z283,Z6018,Z283,Z283⟩,⟨(R u93 Z1492 93),Z7054,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2382,(R Z3261 u128 128)⟩,⟨⟨(R Z694 u16 16),Z6220,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1763 u97 97),(R (R Z7396 u64 64) u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2651 u20 20),Z3645⟩,⟨⟨(R u93 Z1082 93),Z6464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u118 Z1956 118),Z7720,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z2836 u103 103),(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5272 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1380,Z6775,Z1380,Z1380⟩,(R u44 Z2247 44),Z3044⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6070,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1509 29),(R (R Z7169 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2496 49),Z3378⟩,⟨⟨(R u84 Z920 84),Z6270,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1822,Z7520,Z1822,Z1822⟩,(R u84 Z2673 84),Z3771⟩,⟨⟨Z1160,Z6512,Z1160,Z1160⟩,⟨(R u39 Z2032 39),(R (R Z7765 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2876,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5550,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1413,Z6839,Z1413,Z1413⟩,(R u109 Z2316 109),(R u44 Z3068 44)⟩,⟨⟨Z504,Z6122,Z504,Z504⟩,⟨(R u29 Z1566 29),(R (R Z7264 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2550 113),Z3500⟩,⟨⟨(R u84 Z972 84),Z6368,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u44 Z1838 44),(R (R Z7577 u64 64) u128 128),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u118 Z2771 118),Z3866⟩,⟨⟨Z1201,Z6564,Z1201,Z1201⟩,⟨(R u109 Z2110 109),(R (R Z7852 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2958,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5777,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1450 84),Z6926,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2334 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z568 12),Z6164,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1712,Z7337,Z1712,Z1712⟩,(R u49 Z2590 49),Z3591⟩,⟨⟨(R u84 Z1030 84),Z6426,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1870 u108 108),(R (R Z7659 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2787,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1242,Z6616,Z1242,Z1242⟩,Z2171,Z2988,(R (R Z4874 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5211 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,(R (R Z6708 u64 64) u128 128),Z1348,Z1348⟩,Z2233,Z3028⟩,⟨⟨Z293,Z6032,Z293,Z293⟩,⟨(R u93 Z1496 93),(R (R Z7067 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2394 45),Z3320⟩,⟨⟨(R u80 Z712 80),(R (R Z6232 u64 64) u128 128),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1799,Z7497,Z1799,Z1799⟩,Z2659,Z3675⟩,⟨⟨(R Z1119 u54 54),Z6480,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1966 118),Z7730,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2840,(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5300 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,(R (R Z6805 u64 64) u128 128),Z1394,Z1394⟩,(R u44 (R u12 Z2252 12) 44),Z3048⟩,⟨⟨(R u65 Z446 65),Z6088,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1529 93),Z7204,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2508 113),Z3452⟩,⟨⟨(R u84 Z924 84),Z6282,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1826 44),Z7528,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2705 u54 54),Z3795⟩,⟨⟨Z1182,Z6528,Z1182,Z1182⟩,⟨(R u39 Z2038 39),Z7785,(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R Z2891 u128 128),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5605,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u12 Z1419 12),Z6848,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2320 109),Z3087⟩,⟨⟨(R Z509 u76 76),Z6130,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z7291 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u118 (R u113 Z2555 113) 118),Z3506⟩,⟨⟨(R u84 Z1018 84),Z6394,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,Z7599,Z1850,Z1850⟩,(R u118 Z2775 118),Z3875⟩,⟨⟨Z1216,Z6572,Z1216,Z1216⟩,(R u109 Z2122 109),Z2967,(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5939,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1462 u76 76),Z6984,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u45 Z2338 45),Z3158⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z6178,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R Z1736 u33 33),Z7344,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2604 113),Z3615⟩,⟨⟨(R u84 Z1034 84),Z6438,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1906 109),(R (R Z7684 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u39 Z2801 39),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2182,Z2992,(R (R Z4891 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5225 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,Z6748,Z1355,Z1355⟩,(R Z2237 u108 108),Z3032⟩,⟨⟨(R Z297 u72 72),Z6046,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1501 29),Z7093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2420 109),Z3339⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z6246,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7502,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u84 Z2663 84),Z3694⟩,⟨⟨(R u118 Z1139 118),(R (R Z6492 u64 64) u128 128),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u39 Z1983 39),Z7735,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2859,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5421,Z88,Z88⟩,⟨Z1402,Z6820,Z1402,Z1402⟩,(R u44 (R u12 Z2260 12) 44),Z3052⟩,⟨⟨Z459,Z6096,Z459,Z459⟩,⟨(R u93 Z1533 93),(R (R Z7214 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3458⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6290 u64 64) u128 128),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1830,Z7535,Z1830,Z1830⟩,(R u113 Z2719 113),Z3803⟩,⟨⟨Z1193,Z6536,Z1193,Z1193⟩,⟨(R Z2056 u8 8),Z7805,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u113 Z2927 113),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u12 Z1432 12),(R (R Z6862 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u109 Z2324 109),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u12 Z522 12),Z6138,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1604 u79 79),Z7310,(R Z1604 u79 79),(R Z1604 u79 79)⟩,Z2575,Z3545⟩,⟨⟨(R u84 Z1022 84),Z6404,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1857,(R (R Z7642 u64 64) u128 128),Z1857,Z1857⟩,(R u118 Z2779 118),Z3879⟩,⟨⟨(R u84 Z1228 84),Z6588,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u44 Z2138 44),Z2976,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5974,Z247,Z247⟩,⟨(R u93 Z1484 93),(R (R Z7008 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2358 109),Z3211⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z6188,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1751,(R (R Z7352 u64 64) u128 128),Z1751,Z1751⟩,(R u113 Z2614 113),Z3632⟩,⟨⟨(R u84 Z1038 84),(R (R Z6446 u64 64) u128 128),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1937,Z7689,Z1937,Z1937⟩,Z2817,(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1293 93),Z6666,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2186 u108 108),Z2996,(R (R Z4902 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23334 ok23334)
