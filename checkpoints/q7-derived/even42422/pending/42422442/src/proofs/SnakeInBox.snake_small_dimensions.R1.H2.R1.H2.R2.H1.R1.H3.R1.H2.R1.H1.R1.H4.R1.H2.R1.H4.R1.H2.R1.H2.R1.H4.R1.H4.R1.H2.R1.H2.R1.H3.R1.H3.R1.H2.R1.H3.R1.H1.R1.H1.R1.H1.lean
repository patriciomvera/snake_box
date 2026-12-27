import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 6051171644292049518604) (lf 57349)) (node (lf 12416491657) (lf 13423108168) (lf 8560172052492199690288) (lf 12416491657)) (node (lf 117111747289221) (lf 9298239963929923944478) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1130512367248523272) (lf 7315693605) (lf 7315693605))) (node (node (lf 4899086345) (lf 3391829) (lf 8560226075896518934540) (lf 4899086345)) (node (lf 8781505959783715651726) (lf 136347495137296) (lf 134155988795496) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 9150449847353957941294) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 936833944576983060) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 107215269134352) (lf 8560027921910960783380) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 131948912164880) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 1130538758212337712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399830) (lf 900814488306286627) (lf 107762206408726) (lf 10551960982613777399830)) (node (lf 2056371) (lf 954875276826345500) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 131954818023496) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 7305541231908302716936) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7231790286609372577804) (lf 1597587)) (node (lf 11611234443) (lf 131948912164931) (lf 107764488110136) (lf 11611234443)) (node (lf 963880284776317062) (lf 9297969755648862617644) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 792718755963994124) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217707533) (lf 3440993) (lf 81373390077966) (lf 42334217707533)) (node (lf 11216124835161333678096) (lf 954857684640038928) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535523139599) (lf 8855446057362144362542) (lf 44535523139599) (lf 44535523139599)) (node (lf 131957436235950) (lf 1130531059885998102) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 954862087049461892) (lf 138546787147792) (lf 8560117993903508357140) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 774706000279355420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 116560447045686) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 1044942876092203076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 11543273516) (lf 91270471270436) (lf 417827)) (node (lf 95509714830349899516968988) (lf 1135039055815114780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980386013) (lf 138552156323916) (lf 16980386013) (lf 16980386013)) (node (lf 8121098305) (lf 666607518889443336) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 6493992581253686394892) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 14362001475) (lf 891820485607211076) (lf 90673421238059478307602444)) (node (lf 12101424440460528091144) (lf 109962706092076) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 1071941932861472780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863553039) (lf 3244397) (lf 7674638246268285353998) (lf 43433863553039)) (node (lf 7717969971) (lf 900818886352863248) (lf 7717969971) (lf 7717969971)) (node (lf 44535523155985) (lf 100067638165556) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161873) (lf 1130537657895387172) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782210711) (lf 5235040284) (lf 9932996628) (lf 118209782210711)) (node (lf 8120705081) (lf 1116987273641295900) (lf 8120705081) (lf 8120705081)) (node (lf 118211661586583) (lf 7896125303430559924288) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028513516142806) (lf 1130537660177088582) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15369281669) (lf 1080962877555081268) (lf 8560181053094384680996) (lf 15369281669)) (node (lf 12953575599) (lf 7822230222052832739358) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 9298239993616737894484) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 9002758780282980319240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 9076590794773249785868) (lf 2617434119)) (node (lf 26941189316623) (lf 16644333688) (lf 8781587036667273412678) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 123156845821996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 85221681496078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854089) (lf 3506557) (lf 8781587005880947834894) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 12885426192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 1116991671688085556) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 1130538757541249062) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 819744752982736926) (lf 6789149499130388987926) (lf 237595)) (node (lf 516147) (lf 918834384642424860) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 131954281152576) (lf 1007711) (lf 1007711)) (node (lf 8121032761) (lf 16846323828) (lf 8121032761) (lf 8121032761))) (node (node (lf 15503515783) (lf 13087719478) (lf 108862791794726) (lf 15503515783)) (node (lf 581699) (lf 9298059819944828796958) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 138555109113976) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 114358336749576) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 7231763265011608305676) (lf 1138821)) (node (lf 15637881009) (lf 112163272900684) (lf 8560181059691454447664) (lf 15637881009)) (node (lf 8412670170696942895236) (lf 138549069316126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 85221278842888) (lf 16443580645) (lf 16443580645))) (node (node (lf 109960357789828) (lf 3359063) (lf 127552744914956) (lf 109960357789828)) (node (lf 35737416622125) (lf 819741997224149008) (lf 16509747308) (lf 35737416622125)) (node (lf 114912724082885) (lf 8265060175009817395246) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630434348) (lf 1044920335634071572) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1220629) (lf 112163272884240) (lf 6789194534027151147028) (lf 1220629)) (node (lf 65424767508519) (lf 1080980466318344208) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 8855337975369133785142) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 1130512370469748792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095703) (lf 94568939372588) (lf 114359276273686) (lf 12819095703)) (node (lf 9224227824150015983770) (lf 1135019264605519900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1080976068271784012) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128732) (lf 6493893499862860808200) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 8559955859918876213260) (lf 1409359877)) (node (lf 15771984011) (lf 138551552344142) (lf 8781541992974418231352) (lf 15771984011)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 882790748511567884) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 8559964868217642598414) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 11543085072) (lf 132503030849709) (lf 132503030849709)) (node (lf 43435743043599) (lf 9150666020136072118318) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211053) (lf 1130538756467507222) (lf 7584211053) (lf 7584211053))) (node (node (lf 2080563219) (lf 1597456) (lf 7674728321559367811092) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 963857187447488540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 9150593966940080570422) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 1130534361507938372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 1080971124630487086) (lf 96768029491236) (lf 1466531)) (node (lf 12685058221) (lf 16912449564) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1080987063388209230) (lf 1826911) (lf 1826911)) (node (lf 1729450434148171840) (lf 7231799291609604079624) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 90169349013516) (lf 11074183301)) (node (lf 97318390243469) (lf 15033172035) (lf 936856481880997956) (lf 97318390243469)) (node (lf 128106595147973) (lf 9150503889449974857772) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 1130494775464869902) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723245044590043142) (lf 3482023) (lf 7305739393590442262542) (lf 81605370723245044590043142)) (node (lf 12282388627) (lf 1135006070465789968) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 9150449850652492824628) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 1130511269750145062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870385950048390) (lf 131948912074780) (lf 8781695095570539806740) (lf 963870385950048390)) (node (lf 12953526455) (lf 1008901980485435420) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 1116998268757852224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028512710705334) (lf 1044949473161969744) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1368103) (lf 1135014320561684532) (lf 114360215797796) (lf 1368103)) (node (lf 12819226783) (lf 98966650126366) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 138552693194836) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 8560081958509419560968) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 8560117989505461846028) (lf 10134560903)) (node (lf 61026049777679) (lf 16912449603) (lf 130855172161606) (lf 61026049777679)) (node (lf 5302231115) (lf 9298276000423524368428) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 1130538755930636302) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361882121) (lf 3277185) (lf 134149948997646) (lf 44531361882121)) (node (lf 134702322573461) (lf 963880277192015888) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353737) (lf 8265096207105371308084) (lf 132506252353737) (lf 132506252353737)) (node (lf 16309182643) (lf 891809493645049904) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 963859941058854942) (lf 7674638250666331865110) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 918839882200645660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 918844280381472840) (lf 1827037) (lf 1827037)) (node (lf 136905641238713) (lf 1130534363923857512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416508069) (lf 954868685058244672) (lf 11140956198) (lf 12416508069)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 137999849668635) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 9002947931467330224136) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 8559928838321111941132) (lf 1138823)) (node (lf 1044936280432230564) (lf 1080976073842098252) (lf 8781587024572645507120) (lf 1044936280432230564)) (node (lf 56630687899719) (lf 8264925065921484406828) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547813) (lf 1130538755527983112) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3359067) (lf 135249326424076) (lf 11476770955)) (node (lf 62126769446959) (lf 1134993975837704208) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301325) (lf 1116988373153202222) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076637231) (lf 1130500273559961622) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5704491029) (lf 116553870237712) (lf 96766955749396) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 14362001424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 112162400469046) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028021) (lf 1130534360702631992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15101075615) (lf 954870334929666092) (lf 130851950936086) (lf 15101075615)) (node (lf 4362575901) (lf 1080980466318344220) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 9298113888429124780108) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 6124985639985762959368) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 6051207673089068548108) (lf 2483134469)) (node (lf 26941055082509) (lf 963886874261880899) (lf 9002947957855609290808) (lf 26941055082509)) (node (lf 57729796874311) (lf 7527136367765052981292) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 936833944040112140) (lf 15638257863) (lf 15638257863))) (node (node (lf 112159649513604) (lf 3211625) (lf 6493992582353198022670) (lf 112159649513604)) (node (lf 12953460909) (lf 918829986595848208) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 136351119769646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 1130504672546062372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838725143) (lf 107214061027356) (lf 7674737328758622568468) (lf 5838725143)) (node (lf 3825655861) (lf 810742494416699420) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9298276005921082507318) (lf 1761367) (lf 1761367)) (node (lf 113038991888536552793096246) (lf 1130517868967493702) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10773348923200854310916) (lf 819754099167117364) (lf 9076590807967389319204) (lf 10773348923200854310916)) (node (lf 1564735) (lf 9297933719155262193694) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 16107044942) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 8559964864919107715080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3506497) (lf 7305658327697637818380) (lf 1105927)) (node (lf 792728653582860428) (lf 1135039058432458864) (lf 130855037943876) (lf 792728653582860428)) (node (lf 128106595147913) (lf 8855392013067104190508) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1130511268139532302) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86871016292486) (lf 3252619) (lf 7674728318260832927758) (lf 86871016292486)) (node (lf 1482805) (lf 918834384642424848) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 7822320306140008218676) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124957392) (lf 11141341222) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3825393673) (lf 138551552344092) (lf 9076897043945958047764) (lf 3825393673)) (node (lf 136902151184565) (lf 900818886352863260) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553853078) (lf 9150539929242110165056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 1130538760359821392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144907794593103878) (lf 864791194952532022) (lf 7674638259462424887334) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 8264961087021922041886) (lf 12953575609) (lf 12953575609)) (node (lf 942187) (lf 138552827412566) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 8781478916191355863048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 7674728317161321299980) (lf 11208351879)) (node (lf 97318524477583) (lf 95660598853648) (lf 127557308317776) (lf 97318524477583)) (node (lf 13758980235) (lf 98967723868206) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 747682760227078164) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 89620801110032) (lf 1071934784022609934) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 13422362640) (lf 134702591025301) (lf 134702591025301)) (node (lf 131956429430984) (lf 117659824472116) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727329415253) (lf 11812429872) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10478164980977407000588) (lf 10603749406) (lf 8781442895090918227990) (lf 10478164980977407000588)) (node (lf 1548443) (lf 1080969471201902620) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1080973869248528456) (lf 1810587) (lf 1810587)) (node (lf 136905708339384) (lf 138005084799084) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879637129) (lf 12886237248) (lf 7674674293757002055728) (lf 11879637129)) (node (lf 46734412161093) (lf 1116979577060179998) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 698134917183275016) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 134149546344456) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 6051198665889813790732) (lf 1204363)) (node (lf 1044936280432214152) (lf 13690830915) (lf 135251742343216) (lf 1044936280432214152)) (node (lf 98531217821735768159698950) (lf 7084360466799689891884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 738675560435449868) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3539291) (lf 1098955282677858316) (lf 1155085)) (node (lf 62125695672337) (lf 819749693805658128) (lf 62125695672337) (lf 62125695672337)) (node (lf 990906280989769868) (lf 9150539919346505515054) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957436268774) (lf 1130512368188047382) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136283269) (lf 131948912074768) (lf 7231952420594004721684) (lf 117110136283269)) (node (lf 101717107859607) (lf 16107044880) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 8265096208204882935862) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130512371275055172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1835200) (lf 1116987276527599660) (lf 6494001601647080685604) (lf 1835200)) (node (lf 8389107765) (lf 14362001436) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 123158993305676) (lf 6241755165) (lf 6241755165)) (node (lf 8389533793) (lf 7305577260705321746440) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 8559964867118130970636) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 14228414548) (lf 134152767569976) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 9298023798844391161900) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1130531059214909452) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729912964) (lf 3342697) (lf 8560027918612425900046) (lf 112161729912964)) (node (lf 1080969475564880044) (lf 1080959575597105168) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 7822239241346715402292) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 11007123492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 105564055535644) (lf 8560226080294565445652) (lf 118208171532435)) (node (lf 8120639543) (lf 918828887084204060) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856248672278) (lf 7896107289032050409536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775440055) (lf 1130531063107223622) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11611185285) (lf 98961281540148) (lf 107763145932836) (lf 11611185285)) (node (lf 4228309039) (lf 8855220868584682405918) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 117661971955796) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 9002749773083725561864) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 7674638245168773726220) (lf 4764803079)) (node (lf 1433647) (lf 16107044931) (lf 1071964470836559940) (lf 1433647)) (node (lf 128107132035209) (lf 117659287601196) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 10403037198) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 783713206178758790) (lf 3219847) (lf 108861181181966) (lf 783713206178758790)) (node (lf 64325255864357) (lf 954868679756480528) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 109963242962996) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367650955440) (lf 137999850242086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 153935386165268) (lf 774708756708950046) (lf 7305649325995941199894) (lf 153935386165268)) (node (lf 516157) (lf 1008905279020367900) (lf 516157) (lf 516157)) (node (lf 761931) (lf 117660629778496) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 2056300) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745419399) (lf 1116992774085738550) (lf 101166210285606) (lf 11745419399)) (node (lf 12953526449) (lf 105563719991326) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 138553498501216) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 9002893888271801679880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 108861046964236) (lf 13356032135)) (node (lf 131403384938639) (lf 109955994845200) (lf 135253889826896) (lf 131403384938639)) (node (lf 42336231399437) (lf 100067235512366) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 882790749048438804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 107213926793232) (lf 82473304375316) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1117004865827602448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9298239976024551850036) (lf 14430150867) (lf 14430150867)) (node (lf 66528305913909) (lf 138000521330736) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 810742501865848876) (lf 828744802056470550) (lf 1302559)) (node (lf 1564827) (lf 918844280247222300) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 116561655005256) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 5239505895649074839560) (lf 1007731) (lf 1007731))) (node (node (lf 15637733513) (lf 954873077803057219) (lf 9076626843361478115376) (lf 15637733513)) (node (lf 117111747322053) (lf 9298113863140357341214) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1130494775062216712) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 1071931485487726600) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 6124958620587021942796) (lf 90119)) (node (lf 15637880997) (lf 13422362691) (lf 882802291236175920) (lf 15637880997)) (node (lf 8412670172896167502018) (lf 131951999451166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 10402988040) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205138888510980100) (lf 3424597) (lf 936825695555420172) (lf 9740205138888510980100)) (node (lf 8781505959783715618958) (lf 138546786828304) (lf 135255500439656) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 9298023799943902789678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 10403086356) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 109962102112272) (lf 738671709997269012) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 136347495546896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 9150449851752004452406) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320661) (lf 882806692436803640) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399822) (lf 900814494413422636) (lf 8560172038198548529174) (lf 10551960982613777399822)) (node (lf 1400987) (lf 963882476215304220) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 136352864600136) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 7674476113383164837896) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 7305577262904345001996) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 131954482479182) (lf 882806689282687032) (lf 15772000427)) (node (lf 1035937878814244998) (lf 98967589650476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 1130500272888872972) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3473761) (lf 8559955861018387841038) (lf 42334217805837)) (node (lf 11216124835161333661712) (lf 1080958476085461008) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 61028331806791) (lf 9150593962542034059310) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 137998776500246) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087049461892) (lf 138551552344080) (lf 828743702544842772) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 783713199668314140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206549) (lf 8855401025763917086774) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513076) (lf 107762542280772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 13087637548) (lf 6789194542823244169252) (lf 1351843)) (node (lf 12953559221) (lf 16107044892) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1117009263874179150) (lf 14832804045) (lf 14832804045)) (node (lf 8120967233) (lf 8781316786604770230280) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 6789140486433576091660) (lf 10000375941)) (node (lf 97318390292645) (lf 1117015860944044067) (lf 9002902928456405270596) (lf 97318390292645)) (node (lf 12101532530700077023240) (lf 7822338316140471222316) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 1130485979371716622) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3309933) (lf 96766553096206) (lf 43433863667727)) (node (lf 12282405043) (lf 918833285130780688) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 7527136372163099492404) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584161841) (lf 792724804284579878) (lf 7584161841) (lf 7584161841))) (node (node (lf 819742003734659206) (lf 116559171977244) (lf 130851816718356) (lf 819742003734659206)) (node (lf 106115288719541) (lf 1135001672419213340) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 9150503900445091135552) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028513516142774) (lf 1130538759688732742) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 99517413499013) (lf 1080962874132160564) (lf 891802893421166628) (lf 99517413499013)) (node (lf 12953575583) (lf 7896017198347805163550) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 131955623329876) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 6789194527430081380360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 7231952416195958210572) (lf 4764917767)) (node (lf 61026184060967) (lf 16643981379) (lf 9002947965552190685254) (lf 61026184060967)) (node (lf 1044949476249747592) (lf 9150666019036560490540) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712081641) (lf 1071941932995690510) (lf 16712081641) (lf 16712081641))) (node (node (lf 44531361898505) (lf 3539325) (lf 127552879132686) (lf 44531361898505)) (node (lf 93091568025198314593222676) (lf 918844280247222288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 1135006070466002996) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 1130504673351368752) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 918823944785068062) (lf 7305658333195195957270) (lf 253979)) (node (lf 516139) (lf 963870381587218460) (lf 516139) (lf 516139)) (node (lf 680011) (lf 9298276011418640646208) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 16846340214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875364007) (lf 900825489529700416) (lf 8781541983078813581350) (lf 127005875364007)) (node (lf 614467) (lf 109961766567966) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 137998104748044) (lf 1990887) (lf 1990887)) (node (lf 3358995) (lf 8560226073697495678984) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 7305550241306580729868) (lf 1204357)) (node (lf 15637815433) (lf 954875282128011340) (lf 114361021104176) (lf 15637815433)) (node (lf 8412670172895966150788) (lf 7084333445201925619756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 137997836976136) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3408215) (lf 9396125708) (lf 1006739467)) (node (lf 26941189365777) (lf 900806791724777488) (lf 135256305746036) (lf 26941189365777)) (node (lf 114912724082829) (lf 112161863598126) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623227781164) (lf 1130537656821645332) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1946329107) (lf 5235040272) (lf 7231916391796985692180) (lf 1946329107)) (node (lf 65424767508503) (lf 1117009263874179088) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045637) (lf 109963377180726) (lf 64327672045637) (lf 64327672045637)) (node (lf 134706483601589) (lf 12349300792) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12819095695) (lf 94563235029036) (lf 8560226081394077073430) (lf 12819095695)) (node (lf 1548349) (lf 13690830876) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 13690847308) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128700) (lf 6789041405042750504968) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 666609717912698892) (lf 2483101701)) (node (lf 1417261) (lf 1335374) (lf 114361557975096) (lf 1417261)) (node (lf 44535120453701) (lf 9150404810258172526636) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1130511268005314572) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3195235) (lf 675618016679084046) (lf 112711552835723)) (node (lf 12953460911) (lf 819750793317302288) (lf 12953460911) (lf 12953460911)) (node (lf 52232104501263) (lf 9298239972726016966702) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856946225) (lf 747687708499165220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691175955) (lf 89620801110044) (lf 107762072190996) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 1080950779503951900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 123157516910646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 1130537660042870852) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351717) (lf 1135014320159031342) (lf 8560081973902582349860) (lf 1351717)) (node (lf 16980091061) (lf 6715389548831227346974) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 15033172046) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 7305586267904576503816) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 738667311950757900) (lf 13221666949)) (node (lf 103915460010125) (lf 15033983072) (lf 9002947964452679057476) (lf 103915460010125)) (node (lf 110514274869385) (lf 9298077842039919706156) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 792718756098211854) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96217938911371) (lf 3195253) (lf 7674674275065304383502) (lf 96217938911371)) (node (lf 16308953267) (lf 12080021520) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 9298023803242437673012) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074417) (lf 891803996086911014) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386419851398) (lf 136350381572124) (lf 9003056024455457079316) (lf 963870386419851398)) (node (lf 136902151184567) (lf 1135002771930857500) (lf 136902151184567) (lf 136902151184567)) (node (lf 999917328870719638) (lf 1135012667535769664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1112522164304265398) (lf 1130534362313244752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724199943) (lf 12080930868) (lf 127554355527716) (lf 30239724199943)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 123159664394326) (lf 827459) (lf 827459)) (node (lf 3358987) (lf 7674674271766769500168) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208302727) (lf 3539273) (lf 828739304498331660) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 16913031292) (lf 134153707094086) (lf 91276186993368266130636814)) (node (lf 7181279307) (lf 136350985551916) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 698140415546802196) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 138551552344099) (lf 135249460641806) (lf 44533509398541)) (node (lf 103916265447573) (lf 1008916274136809488) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 9150539922645040398388) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 1130512369932877872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1080953531370700830) (lf 96767089967126) (lf 1269907)) (node (lf 1564861) (lf 105558351282204) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 112163608428616) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 1130538761970434152) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11208532105) (lf 963875884313002048) (lf 130853024677926) (lf 11208532105)) (node (lf 1663171) (lf 112160789856286) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 138001057775643) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 127552476479496) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 639588120148426764) (lf 1204359)) (node (lf 1044931881714614408) (lf 1135019264605519939) (lf 127555160834096) (lf 1044931881714614408)) (node (lf 47833655336967) (lf 8855220876281263800364) (lf 47833655336967) (lf 47833655336967)) (node (lf 15369543845) (lf 698136016963354636) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3391835) (lf 1044912086612508684) (lf 13624254603)) (node (lf 62125695688721) (lf 10603446288) (lf 62125695688721) (lf 62125695688721)) (node (lf 990906280989769924) (lf 1135002771931119662) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503521126143666995246) (lf 1130504671606538262) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704687637) (lf 117653516083216) (lf 8560081965106489327636) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 15033171984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 963870381587415094) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205973) (lf 1130537659237564472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1573022) (lf 1008900885470511148) (lf 134150485868566) (lf 1573022)) (node (lf 8389140541) (lf 1117009263874179100) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 116561923440716) (lf 8389369941) (lf 8389369941)) (node (lf 8389599345) (lf 6493920521460625080328) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 6124994649384040972300) (lf 4630618117)) (node (lf 59926672416805) (lf 1080980466318344259) (lf 127555697705016) (lf 59926672416805)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 10403020812) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3228009) (lf 7231862345302922264590) (lf 918828891447050372)) (node (lf 16174686381) (lf 95662746484752) (lf 16174686381) (lf 16174686381)) (node (lf 100949364581849158054887438) (lf 138550143057966) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211025) (lf 882795697320525860) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838921751) (lf 98966985670684) (lf 108861583835156) (lf 5838921751)) (node (lf 66524279136309) (lf 819749693805658140) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 136351656640566) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 13288824902) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10773348927598900822020) (lf 864790095440904244) (lf 7305739405685070168100) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 94568603549726) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1135043453861691470) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 675614718144200712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 91268860657676) (lf 1006706695)) (node (lf 846773498580123788) (lf 1135039055815114819) (lf 134153572876356) (lf 846773498580123788)) (node (lf 128107132035269) (lf 9150539918246993887276) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 891797947900542990) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95667109314694) (lf 3342711) (lf 107761669537806) (lf 95667109314694)) (node (lf 29140480991253) (lf 12214255632) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 8265042163909842763828) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507124957360) (lf 16845684774) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3825377289) (lf 1335324) (lf 6125057705276382412822) (lf 3825377289)) (node (lf 16711622837) (lf 918833285130780700) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 9298113881832055013440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 15570526312) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912192639614982) (lf 954863187500105782) (lf 96768163708966) (lf 10847144912192639614982)) (node (lf 12953575601) (lf 8855256897381701435422) (lf 12953575601) (lf 12953575601)) (node (lf 942147) (lf 9150666047623862812768) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 107761535320076) (lf 13355835527)) (node (lf 105015240155279) (lf 98959536390160) (lf 13959528528) (lf 105015240155279)) (node (lf 15772246155) (lf 7379517380278345973806) (lf 15772246155) (lf 15772246155)) (node (lf 1126030764498567338) (lf 1130494775867523092) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10035389090457605750796) (lf 86865915133968) (lf 9003083042754686468110) (lf 10035389090457605750796)) (node (lf 103915996881045) (lf 112155421147152) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 8855446060660679245876) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 16845766704) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10478164998020038606868) (lf 13087522846) (lf 9076590800270807924758) (lf 10478164998020038606868)) (node (lf 2056381) (lf 1116998268757737500) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 13422411848) (lf 1827027) (lf 1827027)) (node (lf 136905574121656) (lf 1130537662861443182) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 15637815463) (lf 12885450816) (lf 101166881374256) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 1134993975838097438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 698136016694919176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 135249057988616) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 6124985642184786214924) (lf 1335435)) (node (lf 1400875) (lf 13691805772) (lf 9003056039848619868208) (lf 1400875)) (node (lf 127008023060679) (lf 7527082324569524437036) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130493675819008012) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3318163) (lf 6493920524759159963662) (lf 42333143932939)) (node (lf 62126769446929) (lf 864785690750451728) (lf 62126769446929) (lf 62126769446929)) (node (lf 990904631520952460) (lf 9298113871936450363438) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796782) (lf 1130517865746268182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 98966046916740) (lf 131954482479120) (lf 7305739396888977145876) (lf 98966046916740)) (node (lf 135801968418967) (lf 1135043453861691408) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 8855392018564662329398) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 936856485035114564) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 1135001675037114412) (lf 6789149506826970382372) (lf 303139)) (node (lf 4094009373) (lf 1135030259721961500) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 131955086458956) (lf 8389369885) (lf 8389369885)) (node (lf 8389533761) (lf 7674512142180183867400) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 675616917167456268) (lf 9463472261)) (node (lf 90673421184014633310388236) (lf 14227767363) (lf 135252279214136) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 105564659515436) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 76973061922828) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3506539) (lf 91268994875406) (lf 1171471)) (node (lf 1466419) (lf 1116988373152940048) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 7896026217641687826484) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 1044925283906158628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782145171) (lf 109955995164700) (lf 8781587009179482718228) (lf 118209782145171)) (node (lf 4362543157) (lf 963864884028997660) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 9150485886046581620800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775308983) (lf 108862053908550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15369347237) (lf 963869287243235380) (lf 8560172045895129923620) (lf 15369347237)) (node (lf 4228309023) (lf 9150368773764572102686) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 8855446078252865290324) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 7305658325498614562824) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 96766418878476) (lf 1543626759)) (node (lf 26941189349415) (lf 16107724912) (lf 114362497499206) (lf 26941189349415)) (node (lf 1044949476249747652) (lf 8855446056262632734764) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145189) (lf 16845488142) (lf 16175145189) (lf 16175145189))) (node (node (lf 9346855575561) (lf 3391869) (lf 114358739402766) (lf 9346855575561)) (node (lf 64325255864341) (lf 1080969471201902608) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 7822338320538517733428) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506722107568) (lf 1071947981182058534) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 153935386165256) (lf 878296495940796446) (lf 90170020102166) (lf 153935386165256)) (node (lf 499763) (lf 1116991671687872540) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 123158187999296) (lf 1007709) (lf 1007709)) (node (lf 8121131113) (lf 15973179502) (lf 8121131113) (lf 8121131113))) (node (node (lf 15503581351) (lf 1135007172595253302) (lf 107763280150566) (lf 15503581351)) (node (lf 869299194305118384) (lf 7527172388865490616350) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 9298276037806919712880) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 7674737322161552801800) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3457359) (lf 8560181039900245147660) (lf 1122313)) (node (lf 7010555477762724118670) (lf 5234720784) (lf 1044949470007853136) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 7379562416274619760686) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1130511268542185492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82814444134824463330082835) (lf 95668450738192) (lf 675621315213967380) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 1135019264605519888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 131953475846196) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1071953478740197424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696838159) (lf 878300894926897196) (lf 9076626829067826954262) (lf 34636696838159)) (node (lf 2056383) (lf 954873077803057180) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 9298122893429356281928) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 5460866824533992112136) (lf 1007723) (lf 1007723))) (node (node (lf 12416589989) (lf 1117002666804314147) (lf 7305793455477668479024) (lf 12416589989)) (node (lf 112713432342661) (lf 116558836432926) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1130500272620437512) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 1098953083654602760) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 6493893502061884063756) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 13423370312) (lf 7674737344151785357360) (lf 15637717129)) (node (lf 7822338331541218279556) (lf 9298275992726942973982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 16845438984) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3473749) (lf 9002947933666353479692) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 229392) (lf 15972810860) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 105564793733166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630956) (lf 9933119508) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 109964249595920) (lf 6789149498030877360148) (lf 14161436819)) (node (lf 1499191) (lf 138546787237904) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 105565330604086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 1130511270958104632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86441664369572064459407374) (lf 918828892922937388) (lf 7674737329858134196246) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 1008918473160097820) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 138551887888456) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566573) (lf 76974940848136) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1089541) (lf 3359023) (lf 7674512144379207122956) (lf 1089541)) (node (lf 11745452171) (lf 136350381572174) (lf 7674737348549831868472) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7084369473998944649260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 828747552983023628) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 6493929531958414721038) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1116987273641295888) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 9298167915131978907694) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 116560313360516) (lf 1335312) (lf 9002839851673342902292) (lf 116560313360516)) (node (lf 9076653869361651925142) (lf 819741997224149020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 117659958689846) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618382004) (lf 138001863508036) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368227) (lf 900827139535339566) (lf 7231916400593078714404) (lf 1368227)) (node (lf 12953559213) (lf 1135043453861691420) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 14227767374) (lf 16980353237) (lf 16980353237)) (node (lf 7584096321) (lf 9076464691784659927048) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 7231862344203410636812) (lf 11074117765)) (node (lf 97318390292621) (lf 1135030262339436640) (lf 114362363281476) (lf 97318390292621)) (node (lf 12101532530700077006856) (lf 7896125292435443646508) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642313) (lf 738675560569667598) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 3244399) (lf 792711606990929934) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 954862082686615568) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 7822284277342989189172) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 1130504672680280102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963857191810515078) (lf 117653516083228) (lf 134150351650836) (lf 963857191810515078)) (node (lf 12416639157) (lf 11543085084) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 112163071557696) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117028513516011702) (lf 13959913552) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229502117) (lf 1116991674574110772) (lf 8781541981979301953572) (lf 125906229502117)) (node (lf 12819292335) (lf 9150395795362336374814) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 9298276022413756923988) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211529) (lf 7674638242969750470664) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7674674273965792755724) (lf 4765048839)) (node (lf 61026184060943) (lf 16644595832) (lf 127556637229126) (lf 61026184060943)) (node (lf 1044949476249731208) (lf 9298239971626505338924) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145161) (lf 1130534357884059662) (lf 16175145161) (lf 16175145161))) (node (node (lf 44533509398543) (lf 3383707) (lf 9530343438) (lf 44533509398543)) (node (lf 101716973740181) (lf 109956397858832) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579145) (lf 12080234548) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880275) (lf 882802294390292528) (lf 16577880275) (lf 16577880275))) (node (node (lf 221203) (lf 918821190502998046) (lf 91269531746326) (lf 221203)) (node (lf 417835) (lf 1008906378532012060) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 136352327729216) (lf 1007691) (lf 1007691)) (node (lf 136905775554745) (lf 127553751580776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486322024707295297670) (lf 900827140743299136) (lf 114360350015526) (lf 8486322024707295297670)) (node (lf 680003) (lf 7896125284738862252062) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 137998641618964) (lf 1892547) (lf 1892547)) (node (lf 3391763) (lf 936823496532164616) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 7674485122781442850828) (lf 1335429)) (node (lf 15637880969) (lf 954875276826345539) (lf 8560226095687728234544) (lf 15637880969)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1071941932593037320) (lf 15638241445) (lf 15638241445))) (node (node (lf 80396297311661228071944203) (lf 3424599) (lf 130851279847436) (lf 80396297311661228071944203)) (node (lf 62125695688749) (lf 918821190502694928) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510062301381) (lf 963865983540903982) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 738675561106538518) (lf 1957999) (lf 1957999))) (node (node (lf 1946329093) (lf 13086867472) (lf 7305703368091958116372) (lf 1946329093)) (node (lf 65424633258023) (lf 1135023662652096528) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 7896125297933001785398) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 16845832248) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14966579343) (lf 107213927071788) (lf 127553416003606) (lf 14966579343)) (node (lf 4362575925) (lf 136347495546908) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 8855392030659290234956) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 7674485120582419595272) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 8781316788803793485836) (lf 4630585349)) (node (lf 26941055131685) (lf 639043) (lf 936849884811231288) (lf 26941055131685)) (node (lf 57729259987013) (lf 100067101294636) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 891797947766325260) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3309923) (lf 8781325797102559870990) (lf 112711552835717)) (node (lf 16174686383) (lf 864786790262095888) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 131953073193006) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211049) (lf 792723704772952100) (lf 7584211049) (lf 7584211049))) (node (node (lf 5838659603) (lf 94568939094044) (lf 8560172037099036901396) (lf 5838659603)) (node (lf 1515577) (lf 10603446300) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 9298239977124063477814) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 1130538759554515012) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338053) (lf 11678277678) (lf 8781442902787499622436) (lf 29140078338053)) (node (lf 16980091053) (lf 7527046288075924013086) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1117024657037197390) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 7674521149379438624776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9002749775282748817420) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1117024657037197347) (lf 127556503011396) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 112161729380396) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044872) (lf 1130504671069667342) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 96217938911367) (lf 3277173) (lf 101164599672846) (lf 96217938911367)) (node (lf 16308920467) (lf 864791188308672528) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434513) (lf 105565196386356) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507191877809) (lf 1130512369261789222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675913) (lf 138549404860444) (lf 9076843000750429503508) (lf 1543675913)) (node (lf 16711622839) (lf 11677319196) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 12885540928) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 1098992668690514000) (lf 2039929) (lf 2039929))) (node (node (lf 10846928735012479320070) (lf 12080144436) (lf 11006738468) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 7527091324072197799966) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 131955757547606) (lf 876647) (lf 876647)) (node (lf 3391755) (lf 101164197019656) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 8781478918390379118604) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 86863432089616) (lf 135253218738246) (lf 91277957943850287122169870)) (node (lf 5167996939) (lf 138550008840236) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133265261412394) (lf 1130485979774369812) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44533509398537) (lf 10938974224) (lf 1044913186124136462) (lf 44533509398537)) (node (lf 101716973625493) (lf 1117002666804314128) (lf 101716973625493) (lf 101716973625493)) (node (lf 131955422757064) (lf 9298113875234985246772) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 936845489918836784) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 8560081966206000955414) (lf 1269899)) (node (lf 1548467) (lf 954868679756480540) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 963880277192065096) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 130852286480492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637733541) (lf 1080969474624847936) (lf 134151559610406) (lf 15637733541)) (node (lf 1728707) (lf 963857187447881758) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 2056219) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 9127690248) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 8781289767206029213708) (lf 1335431)) (node (lf 1044936279761125512) (lf 1135019269370642508) (lf 11812044848) (lf 1044936279761125512)) (node (lf 98531217785703672605851654) (lf 9297942734051098345516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867796758692) (lf 698139315498287116) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13624270987) (lf 3440987) (lf 8781695091172493295628) (lf 13624270987)) (node (lf 35737416605713) (lf 783720896249823248) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 11677581358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 1130511268676403222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 123156241842192) (lf 792714905525813268) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 1117024657037197328) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 1008906378532208694) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 1130538758749208632) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1835166) (lf 1080958479508570156) (lf 135249997512726) (lf 1835166)) (node (lf 4094074925) (lf 1135023662652096540) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 117661435084876) (lf 6241820701) (lf 6241820701)) (node (lf 8389599329) (lf 6789068426640514777096) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 7231799293808627335180) (lf 2483200005)) (node (lf 59926672416781) (lf 1135023662652096579) (lf 12348915768) (lf 59926672416781)) (node (lf 57729259986953) (lf 8855301941074556616748) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 16845471756) (lf 16577847527) (lf 16577847527))) (node (node (lf 112161729912970) (lf 3260777) (lf 7305649321597894688782) (lf 112161729912970)) (node (lf 132504104607917) (lf 954858784151683088) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465358) (lf 7084369478396991160372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210993) (lf 891802896575283236) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832447049751) (lf 107214463729692) (lf 8560181044298291658772) (lf 47832447049751)) (node (lf 4362543159) (lf 864785690750451740) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672326) (lf 138550679928886) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775538359) (lf 16845946950) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274414894044026257412) (lf 918841538447507508) (lf 101166076067876) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 6715398556030482104350) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 16643981390) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 90169080578056) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 747674511205515276) (lf 1543577607)) (node (lf 846771849111306380) (lf 1135039060579942512) (lf 135253084520516) (lf 846771849111306380)) (node (lf 114912455598217) (lf 9298113870836938735660) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 1130512367651176462) (lf 16175145191) (lf 16175145191))) (node (node (lf 95668115988618) (lf 3449251) (lf 882783599538503694) (lf 95668115988618)) (node (lf 64324987412517) (lf 900825483422728208) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 8855337974269622157364) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 1130531060959739942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1261038683465875464) (lf 548892) (lf 6493992586751244533782) (lf 1261038683465875464)) (node (lf 16711688377) (lf 954862082686615580) (lf 16711688377) (lf 16711688377)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 16846225512) (lf 8121147497) (lf 8121147497))) (node (node (lf 88859811120685952352403462) (lf 963870386754863158) (lf 792724801130463270) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 100066161770526) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 131956428636256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 107761266884616) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 882782500026875916) (lf 11208417415)) (node (lf 131403519221903) (lf 100059182235664) (lf 130855843250256) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 7896026214343152943150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 828743703551475732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389090457605750792) (lf 94568939094032) (lf 6789077440436839301140) (lf 10035389090457605750792)) (node (lf 134702859460757) (lf 1008918473160097808) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 1130531061630828592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020038606860) (lf 783720904101576748) (lf 7674674279463350894614) (lf 10478164998020038606860)) (node (lf 1564851) (lf 1135012667535654940) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 8855392028460266979400) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 1130538762373087342) (lf 2056315) (lf 2056315))) (node (node (lf 12416508041) (lf 13087801408) (lf 828759095707631664) (lf 12416508041)) (node (lf 97926681115941660810297348) (lf 10603839518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 698139315229851656) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 1044909887589253128) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 6493920523659648335884) (lf 1597579)) (node (lf 3154485291) (lf 116553870327875) (lf 1098975073887158320) (lf 3154485291)) (node (lf 127008023044231) (lf 7822230229749414133804) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 747682759690207244) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3375457) (lf 6789068429939049660430) (lf 24740957921293)) (node (lf 11216124835161333678124) (lf 900814488306286608) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 990906280989720716) (lf 116559910174766) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1080995317913796782) (lf 10403102742) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 116558232961156) (lf 136350381572112) (lf 7674674278363839266836) (lf 116558232961156)) (node (lf 135802505322647) (lf 16643981328) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470319253) (lf 9150539923744552026166) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 13154607172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 1135014320024813612) (lf 7231871364596804927524) (lf 319523)) (node (lf 8389107757) (lf 15033171996) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 9298276018015710412876) (lf 15101305045) (lf 15101305045)) (node (lf 8389402689) (lf 81372987424776) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 9076473701182937939980) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 14228676692) (lf 7674737355146901635140) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 7527172396562072010796) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 85221547278348) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 3178861) (lf 747675610717143054) (lf 25840603766799)) (node (lf 3691421747) (lf 1135002771930857488) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 8264961099116549947444) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194641) (lf 90170356236324) (lf 7584194641) (lf 7584194641))) (node (node (lf 100615985488007) (lf 112155286855708) (lf 9002947938064399990804) (lf 100615985488007)) (node (lf 66524816023605) (lf 1008900880973791260) (lf 66524816023605) (lf 66524816023605)) (node (lf 12618104422856248573974) (lf 109964048269376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 135805995245751) (lf 138001997725766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148056197) (lf 1008905279020367907) (lf 882795694166409252) (lf 12148056197)) (node (lf 4228243487) (lf 9297942726354516951070) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 123159530176596) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 792710507479302156) (lf 2617368583)) (node (lf 26941189349391) (lf 1135043456478969976) (lf 8560226107782356140102) (lf 26941189349391)) (node (lf 936859236700815496) (lf 9150593961442522431532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712016101) (lf 1044920335231418382) (lf 16712016101) (lf 16712016101))) (node (node (lf 26939175854093) (lf 3416479) (lf 8560226076996030562318) (lf 26939175854093)) (node (lf 64324987297813) (lf 1116998268757737488) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 112162266251316) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 1130534359494672422) (lf 7986913395) (lf 7986913395))) (node (node (lf 153935386148872) (lf 783715955963707422) (lf 8560027923010472411158) (lf 153935386148872)) (node (lf 499755) (lf 1135006070465789980) (lf 499755) (lf 499755)) (node (lf 778323) (lf 9150666030031676768320) (lf 778323) (lf 778323)) (node (lf 8121131065) (lf 16846274670) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282290311) (lf 12215148598) (lf 882796793678037030) (lf 12282290311)) (node (lf 1597507) (lf 900806792127774750) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 136355548954736) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 108860778528776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899020807) (lf 3539279) (lf 891789699281633292) (lf 4899020807)) (node (lf 8781505959783715651750) (lf 116553869918224) (lf 15570141288) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 7896071250339426730030) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 891797948303196180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 98966985670672) (lf 7305649324896429572116) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 13690830864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 136351522422836) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187077582389300) (lf 1130534360165761072) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10551816850382935736334) (lf 864785697394393132) (lf 7305793441184017317910) (lf 10551816850382935736334)) (node (lf 1466539) (lf 1080973869248479260) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 117661166649416) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 6051162634893771505672) (lf 2072827) (lf 2072827))) (node (node (lf 11879620745) (lf 1117002669690388552) (lf 7674728336952530599984) (lf 11879620745)) (node (lf 117111478853765) (lf 8855401012569777553438) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 882790748243132424) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 9003083039456151584776) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1106053) (lf 3522847) (lf 6789041407241773760524) (lf 1106053)) (node (lf 12416589961) (lf 112155421147203) (lf 108863462883376) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 136350046027806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1130531058946473992) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004101) (lf 3539285) (lf 9076734909961325903884) (lf 13490004101)) (node (lf 1450033) (lf 774706000279355408) (lf 16375513196) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 109962840309806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016382146554406048989228) (lf 16845537300) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 112155286855696) (lf 91269397528596) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 638992) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 900819986267308086) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 891813891691561016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546511) (lf 918841537910636588) (lf 108861718052886) (lf 10671546511)) (node (lf 2056347) (lf 1117004865827602460) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1008918473160114252) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 5460875831733246869512) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3408175) (lf 81373255860236) (lf 872488965)) (node (lf 15772016811) (lf 138546787237955) (lf 108863999754296) (lf 15772016811)) (node (lf 1035945575395639430) (lf 7527091331768779194412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1130504670935449612) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 82472901722126) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1135001672419213328) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806735) (lf 123156980039726) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 1130537656955863062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 548880) (lf 7305793440084505690132) (lf 1237015)) (node (lf 9076626847213796245654) (lf 918821190502694940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 8855446061760190873654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 1071964473856475204) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1400995) (lf 918841538044854318) (lf 7305703376888051138596) (lf 1400995)) (node (lf 16980123837) (lf 16643981340) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 14362001486) (lf 16980353229) (lf 16980353229)) (node (lf 1729450434685173824) (lf 6124994647185017716744) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7305649320498383061004) (lf 13221601413)) (node (lf 103915728511141) (lf 15033720928) (lf 8560226106682844512324) (lf 103915728511141)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044900) (lf 747682759824424974) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 8781442890692871716878) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 1116991671687872528) (lf 16308936883) (lf 16308936883)) (node (lf 44535523123217) (lf 7896071253637961613364) (lf 44535523123217) (lf 44535523123217)) (node (lf 7583965233) (lf 882796796832153638) (lf 7583965233) (lf 7583965233))) (node (node (lf 963870386419851410) (lf 131952334995484) (lf 135249863294996) (lf 963870386419851410)) (node (lf 136901614297269) (lf 864786790262095900) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116066455) (lf 963875879145553984) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 16846028880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 9002902910864219226148) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 9297969747952281223198) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 136353669906516) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 96766150443016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 101164465455116) (lf 9597689991)) (node (lf 25841409253391) (lf 16912769148) (lf 13288439878) (lf 25841409253391)) (node (lf 1663051) (lf 131952938975276) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 1130537656418992142) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175837705) (lf 3211649) (lf 130851414065166) (lf 26939175837705)) (node (lf 99517816152213) (lf 954873077803057168) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 7896161325630509187124) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880243) (lf 1130511270421233712) (lf 16577880243) (lf 16577880243))) (node (node (lf 221195) (lf 86866653634590) (lf 6789194535126662774806) (lf 221195)) (node (lf 1007667) (lf 12214255644) (lf 1007667) (lf 1007667)) (node (lf 104576584825608356753915930) (lf 138551351017536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775456441) (lf 138004279427176) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879637157) (lf 918839888039215168) (lf 127554489745446) (lf 11879637157)) (node (lf 1614019) (lf 8855355976573503766558) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 137998775836694) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 8781587002582412951560) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 78074720927756) (lf 1597573)) (node (lf 828759099600830600) (lf 1080976068271767619) (lf 936845486764720176) (lf 828759099600830600)) (node (lf 47834058006599) (lf 7895990184446622285868) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1130534357481406472) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3473751) (lf 134149814779916) (lf 9597722763)) (node (lf 35737416622097) (lf 86866653331472) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 1080959575597367342) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 1130494776001740822) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3557007381) (lf 116559171977232) (lf 7674638249566820237332) (lf 3557007381)) (node (lf 65424633159703) (lf 14227767312) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 8265060179407863906358) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028053) (lf 1130531062167699512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140077751713934) (lf 954857689941966892) (lf 10067214358) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 639004) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 9150539935839179931724) (lf 6510321693) (lf 6510321693)) (node (lf 139104999932092) (lf 78074452492296) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 9002677717688710758412) (lf 1409392645)) (node (lf 24741897609229) (lf 1597518) (lf 8781587028970692018232) (lf 24741897609229)) (node (lf 40136939708425) (lf 7379562415175108132908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130512367516958732) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567463469188) (lf 3178857) (lf 6125057700878335901710) (lf 94567463469188)) (node (lf 132504104607919) (lf 900815587817930768) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929465414) (lf 9298276001523035996206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 1130500274499485732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 107213926793244) (lf 882786898073387028) (lf 3691241495)) (node (lf 35737953558581) (lf 783720896249823260) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 131953610063926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 936857584546742342) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10773348927599370608674) (lf 11677491246) (lf 9002803831672416895012) (lf 10773348927599370608674)) (node (lf 1135012671898681516) (lf 8855211861385427648542) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338079) (lf 1135039055815114830) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 82472499068936) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 6789149493632830849036) (lf 7231862348606289805445)) (node (lf 846773498580123812) (lf 1117024659922944112) (lf 13154222148) (lf 846773498580123812)) (node (lf 114912455614601) (lf 11543363628) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 882790748645785614) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 783713206178758790) (lf 3342709) (lf 8781478919489890746382) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 900819985864507408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 900818886755680308) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 1130517866820010022) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825393685) (lf 138546787147804) (lf 1098959680724369428) (lf 3825393685)) (node (lf 12953526453) (lf 864790088797028380) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 8855392024062220468288) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147509) (lf 1130537660848177232) (lf 8121147509) (lf 8121147509))) (node (node (lf 10847144912193109418018) (lf 13087703092) (lf 6789194543922755797030) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 819741998834958366) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 136353804124246) (lf 843843) (lf 843843)) (node (lf 3490059) (lf 828737105475076104) (lf 3490059) (lf 3490059)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 7305793435686459179020) (lf 10134610055)) (node (lf 97318524510351) (lf 94560953008144) (lf 1044943972449714246) (lf 97318524510351)) (node (lf 15772262603) (lf 8264952088618760306734) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1130493676355878932) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035244958226898321416) (lf 4496523280) (lf 8781695092272004923406) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 1135017065582231568) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430988) (lf 116560312827956) (lf 131956429430988) (lf 131956429430988)) (node (lf 66528306159701) (lf 1130517867491098672) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478020865789331144716) (lf 10940039198) (lf 792716005037441046) (lf 10478020865789331144716)) (node (lf 1548459) (lf 963875879145439260) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1008916274136858696) (lf 2056413) (lf 2056413)) (node (lf 136905708437688) (lf 138004682096748) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416589991) (lf 1135012670153392192) (lf 135251071254566) (lf 12416589991)) (node (lf 1613893) (lf 1080950779504345118) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 10402881644) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 130851011411976) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 9076437672385918910476) (lf 1597575)) (node (lf 1044936280432230536) (lf 13691543628) (lf 130853695766576) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 95669054717996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 666609718919331852) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 1071933684510982156) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 810742494416699408) (lf 62126769446957) (lf 62126769446957)) (node (lf 936861435992506508) (lf 8265096203806836424750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058031) (lf 891797948437413910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 131952334995472) (lf 8781442893991406600212) (lf 117110136283283)) (node (lf 101717107957927) (lf 1135039055815114768) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509764628) (lf 12214452278) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641074869) (lf 891820488761327684) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15033958558) (lf 1080971124496269356) (lf 8781695096670051434518) (lf 15033958558)) (node (lf 4094074909) (lf 14227767324) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 8855446073854818779212) (lf 8389369933) (lf 8389369933)) (node (lf 8389599297) (lf 7231790284410349322248) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 82472767504396) (lf 4630683653)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 130854232637496) (lf 59926403915789)) (node (lf 57729796874309) (lf 9150449846254446313516) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1044920335097200652) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3309929) (lf 90169483231246) (lf 918828891447050372)) (node (lf 16174817457) (lf 1008901980485435408) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929432590) (lf 7527091336166825705524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194665) (lf 1130512369127571492) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985488019) (lf 100066497314844) (lf 114359142055956) (lf 100615985488019)) (node (lf 66524816023607) (lf 900814488306286620) (lf 66524816023607) (lf 66524816023607)) (node (lf 12617996332616565440534) (lf 900825483825446976) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775440087) (lf 1044943975603830854) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12148121765) (lf 98966985883700) (lf 7305793448880598712356) (lf 12148121765)) (node (lf 4362592287) (lf 7527055295275178770462) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 16912449614) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 8781388844198808289288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 6789194529629104635916) (lf 2617319431)) (node (lf 846773498580074636) (lf 16107462768) (lf 1044942872938086468) (lf 846773498580074636)) (node (lf 128106595131529) (lf 116559775957036) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 936833944174329870) (lf 16712016103) (lf 16712016103))) (node (node (lf 95668115988614) (lf 3187075) (lf 7674737325460087685134) (lf 95668115988614)) (node (lf 31339638464533) (lf 105558351282192) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 9298059832039456702516) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124760752) (lf 91269867864102) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 153933104447496) (lf 1597468) (lf 6789140491931134230550) (lf 153933104447496)) (node (lf 1116998273120780468) (lf 963869282075574300) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761939) (lf 9150548936441364922432) (lf 761939) (lf 761939)) (node (lf 8121147449) (lf 1269868) (lf 8121147449) (lf 8121147449))) (node (node (lf 12282355879) (lf 1080963977066709046) (lf 9076590809066900946982) (lf 12282355879)) (node (lf 12953559217) (lf 8855301933377975222302) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 136354475212896) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 882780301003620360) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 7674737324360576057356) (lf 13355901063)) (node (lf 96218744414351) (lf 105557411463184) (lf 134154378182736) (lf 96218744414351)) (node (lf 1679437) (lf 8264961095818015064110) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 1130504671472320532) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035389090457605734408) (lf 94562496643088) (lf 7674521155976508391444) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 1080976068271767568) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 123157382692916) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867061) (lf 96767426002992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663780156267462668) (lf 878297596391964716) (lf 101165136543766) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 12885426204) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 9298113886230101524552) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 1130538762775740532) (lf 1024123) (lf 1024123))) (node (node (lf 15637880999) (lf 109956397858883) (lf 9002839867066505691184) (lf 15637880999)) (node (lf 97926681115943859833552900) (lf 9150539910550412492830) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130485978969063432) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 8781695088973470040072) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335443) (lf 3391789) (lf 6789068428839538032652) (lf 1335443)) (node (lf 11745468587) (lf 117653516173379) (lf 7674728341350577111096) (lf 11745468587)) (node (lf 1035945575462789314) (lf 8264952087519248678956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1130494775330652172) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 3408225) (lf 7674512145478718750734) (lf 42333143965709)) (node (lf 11216124826914795126800) (lf 918828887084204048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 61028331806795) (lf 117659421818926) (lf 61028331806795) (lf 61028331806795)) (node (lf 131957436268718) (lf 16845553686) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 116560313360530) (lf 138549404860432) (lf 101165002326036) (lf 116560313360530)) (node (lf 135801968320663) (lf 16912449552) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 9298113876334496874550) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 16845930564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 11544059948) (lf 7305658340891777351716) (lf 352291)) (node (lf 8389107741) (lf 1117024657037197340) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 136353133035596) (lf 15101305037) (lf 15101305037)) (node (lf 8121098337) (lf 8559955857719852957704) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 6125057699778824273932) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 14362632278) (lf 108864805060676) (lf 90673421238057828838834188)) (node (lf 12101532530700077023300) (lf 900814488709169196) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 137998105411596) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 3195245) (lf 6789194530728616263694) (lf 43432789811215)) (node (lf 3691405331) (lf 11677319184) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434573) (lf 9150404814656219037748) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194609) (lf 137999716024356) (lf 7584194609) (lf 7584194609))) (node (node (lf 118208171532423) (lf 112163272884252) (lf 127553281785876) (lf 118208171532423)) (node (lf 8120639541) (lf 1080958476085461020) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 918839882334961728) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 1130534361642156102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369412773) (lf 1008905279020490804) (lf 108862657576996) (lf 15369412773)) (node (lf 12953575607) (lf 95668115193886) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 9150666041026793046100) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 91268592222216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9002803818478277361676) (lf 4764852231)) (node (lf 61026184060971) (lf 1135043458626453624) (lf 936857581392625734) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 9298167914032467279916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 1130531059349127182) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 3473789) (lf 936826795067047950) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 1135012667535654928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843385361) (lf 1008905279020580916) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 1130537658029604902) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 810737553727979550) (lf 6494001593950499291158) (lf 1269787)) (node (lf 1007677) (lf 12080021532) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 9298239982621621616704) (lf 778315) (lf 778315)) (node (lf 66528306077753) (lf 16375832692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15503646887) (lf 12214362166) (lf 7674737338654227218470) (lf 15503646887)) (node (lf 565315) (lf 8855337962174994251806) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 138554572243056) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 9002902895471056437256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899020805) (lf 3375445) (lf 114358605185036) (lf 4899020805)) (node (lf 8781442908838841073806) (lf 123151744991248) (lf 130857453863016) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 8855301942174068244526) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 1130512368053829652) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 105564055535632) (lf 90169885884436) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 116553870327824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 1130537658700693552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960965571011592206) (lf 878307491996762156) (lf 7674728322658879438870) (lf 10551960965571011592206)) (node (lf 1466523) (lf 13422362652) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 123158724870216) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 6493884492663606050824) (lf 2056435) (lf 2056435))) (node (node (lf 15637815461) (lf 1135017068199903304) (lf 107763951239216) (lf 15637815461)) (node (lf 125908377247941) (lf 117658348077086) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1130511267736879112) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 5460875833932270125068) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p34852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9bc1c442e585d60b941c4537d833a4df29fbc66b0d0d4fd60c380d0a7e717942f38022a7e30f84187862727ba4f3e9e78862a7d3182c9f453ef8a7e16129c6c18727194fb612c80d291a7010c05848ab908e234a122c8d911561752048c0430122091405753eb833a015c9bec62926f94fa62248668a7cf0f7c01683f4a7cb14c41828148a7c71b7c3a153e18fbe1ffa9efc19d0c520c3c0e953dd833a18ac0e947cd8f9a02329edc8dd113e16fa9ecc26103a14f5e12c80d8a7ab218c9e781d0a7a7010c05c53d18d6e191a45cc8b910394f3e44d881aa79b15d424953cb8bee192a9e4c6350e964f1e2f486a2a78b192c20a93c3a6ca22ba2a8c26303a1153e2a785730aa14c0603c9300a78313e42a653bf8dbe183c2f948a987ce22a29dec04327094eae18793aa9173211c45c8646a7770f640c946278c4e14cc20b47c791361f1a194c63b00da1092193c32706ea0ca29abc19b26ad4ee639082c70e494eae0ce93aaa76f067418481d326d619329dac19d04c207449d9c0c5276320643ebc8d10fad4ebe005800702854eb60038144a757187c03081d28e8f1b7c3b28746883f0fa420f4c2180e6108a181c1bd02320bfe181836d05fd3066229860b0cd1052e0a58ccb073a30620a5c393071a0e3c61041478296004c0a353a981fa046a395c6fb0dee2e4a392c72b0bb61c929d3c4e30b3e1272410c8c91041354e37b86f91aa54e9630e864aa747087413653a18c26071a28dc51b0b094e7e04780aea73b1b7c391539b878a0c829ccc0fd02894e5e2eb85d90d354e5626680c10d1e43826c3c4cd09c213646c3539381422e129c8c847117106c60cd8031046e06c29c7c0fd02414e3604780ce8e93023c05947458e8a178c3a4538b834a079631e81e4a6970f049a5538987ce16742cf840a9077235441d5387849e095c11080b0a70b023c058538382da02c2465c8d911954e0604780d0a6ff069c1108022a6fb0c240e9537b8c5610561f08414a6f34a2c3af923aa6ef0f840328416919b203c46388cca6eb1d4c9195373809604729b8c1a50c7217ca9b7c3710b092b269b78ac90dea2b129b7c6f70df22c32405c083101623643e2482f91a220ba9b6c64903a24dae34f88ae9057235c415532f80264cba9b4c21f04f53a2e78982d71d15220e46a8882a6cf17cc3bf86e50b0906d60cd92df03690fce1ef83f2a6cb235c4305363833606c29b0c06901114d7e3168668a6b31dfc9ac535d87be17ec21b83f2a6b71f4440653598dc216129abc2d70bfa00d40d9478d8e3a1e3205cc0fd023902d605a800901714d562d183f909294d4e0b183bb025e06029a8c163077a030c0c1534f8cc2139436d534d8e321c1c2f9534b843e0a9c14053498b66058c098817f268f14e49a2c7b910014d0e6ea87931bad4d066ad8dd50f3637623c7c5a70f1d049615786d2823f047c00581248f63012c20247af800a1ec43d7533f8cde11d299ec4910171109e03b84268fd723543f5442787d2151c31d8426a677182c20153398d621864326451f8bfa06c228cc5190a3e161299bc63d0ee14cd630c86ad0c994cce0c39331828a4cbe00c80d0a65b0b2c1c4532b85860c8a993c187264e033a994c04b02414c9e00c8144a64b0eac1d681c6970f235c4574b41954a2e1c0508b40a6470f9c0d1804d00454c8627c8584a63f15042c24e639cca398c2c2531d888e4c3298dc613009a101a42ec89b10b94c660c381430032033a98bc8d910154c560c380d4a6271134981c6312619204e0c393028f6f1edc409409782da025a988c09f01422cfa987c09501a110861f48420a61b0fa4211530b8c6e18fc13e530187d24c02984cc6b0f2a31b297bc3c107b51ff697b87fca60f12c4982c7bb10054c0e068801902854c0631f8422a5ff06940f252fd87460f6a97dc0fd02854be610f82a505014bde472889ca5eb168c29452f38c764bc61f48426a5df0fa431f8426a5db069431f81e4a5d7167c2718494a5d3216c3e8c8d10fa121de47288769183234446052e78dbe1c8241ac59f09291efe3df8834a5cb1684971c3ab111b1df43c7485991b22162444c8e5111121ee3ef889e8f771eec43d481f91ba207a3dcc7b911194b8615583daa5bf217444d8810a5bb0e9495e52db906623543fa52d986aa199c3b852d790b2236445852d582d205b406852d385360a4455752938baa4a4c45e52d1843e09f2967c62f0cd14b3610f81bb049d4b2e2eb8742a593178c2f48698a58f175c2ec8698a58b4a4447052c38c6a1d0a960c1a703520e2295fc5590fc212d43df887ca57b087c12952bb86de09f295cc77d075a1e4295bc06f01a14ad63dd87dd01e51fce42587df91ba1fca3dec7bd0fbd4ace0db83a9049920c646e8830a5630fac1f68584a55f122c2c252ad873a166c94752ab89ea14e2954c67b04794a9e10f83a907114a960b0859b02e51f063e088890a714a8e15e83129153183c20446a190121a7e46b881481af1a7c2f086a081ab035400880d690a71efc42947ad8f5a22a42ea482591ca2092950c4f90a554a7e0de821491b7237446d529d80ce034294dc849253323943fe4805914a201294bc36d06454a561d4824ea527235c45452918f7a1fe2947c161013a05d4624c0f315f31fcc46e87da954b2be4624809f15492be604e80a315f14a3633983830b09) (ReplayFast.packedGroup 6 0x3ade25384a523893ad629288a895db01b421048e58eb2239242dc06d251d1f5e2388096818f3ad475b8584814f1ecc40d402f80d24d840058149060a05140bc80a7251e00ec8e4820b03f200bc06384a5216d031e85a9047234e467c07287d6805f029c0fc820b26c201a40058149060a031c947803d00764724017937b10b642ba017d0b5208e037c01740c780d2029c94793610076010400591c9028a05240bc830515da01a410581f9018e131c2529047233e469c3ebc08b00ba09843eb4aeda16a10ac85940c7818e039406f9040818f031c21591a5233a18ac06440a7a6c200ec0208025001601a48e48149060a46eca0e80a7217242d480090b30c3a4ed442b88590d3e22c49ee93b1215e1b140f890b0814f50748e4806926c2010401d800b02920c148dd803d014e12949bd885b95ca0c0e07280df208207c481f40a7804a470482391b721fa037c045847d276a216c3e880a7021e04445608ae7068a0b0c17c830323660e8c38b8ad506822bb2a0ec069084150669b593b0a37710848dd91c1086e46da9fbd3b10bf600dc458885907e9470e32485f723854fc630e8414a7cb0174a0e53bf8c3e07429d8c5fb0c91032602e826103a24ec4064537ba6f64f3c9ee53b7854220ac0e647d7818a4ec40e640c7a16a411c045919f234e098402e802f018e03f43eb814910320c140e653b588fa4d729bac7730dbe1dc28ddc431085646ea9b6d447216e46a48d0881d8c56098440e937a81f317e43af864e805f469c85a919f21fa411c0ce826100ba00bc04580c70faa1f5c40c81cd03a20c142e7814901f21eba9afd44b0c56098440e5327a5921d0298cd2c726bd4b368df843123952076432881d03a14ac68df842b23714aa631f8424a51f18c4212528da562508a474c05d2769239630f93b691bb0e6c94748d7808650da46ac61f26d9232630f9418918f187ca1348ab8c4622aa45dc06f263122b60379326902701bc40948a58f024a3244dc39d255122661f39444912f01d49f248958d564fda449c3e7277d224603293f08c4f0f84313473180ca1cc2439c75126e9147e0cd851e8f1b1df43c6417382c205ca0bec16302f9060e0b181828f0f1ddc3c341af833606ba0d9c19b036505d60b0817482ef05840bb416f82c205ba0b8c16102e10fde1ef83f6830b058c0c2418182c606020bfc16302fd07560ce81d4839b06740e6441787c2105a0e8c19d03a1073e0ce81ce90ab0a94966441987c21062403c855100d1fee42a87fa8fdf21543f747e190aa1f823d5c8a50f55211e45288728fdb22943f647b5908e1ed23d9c89b0f65218e44d88628fa7226c3e94871919221c2434c8c910d11f7646487dc9067235441947e391ba1f8a3e7c8dd0f9d1f2e46e87ca8f9b23743e6486f91ba21ba3f2c8e50fc903ee47280fa811b2394046483791ca20da1d0c8c70741211646388e8800b235c002466d917619b22eac8ad0ba9159e44c8566908722542b34841912e159a3f2c8910acd1f8e4498566874321141d0436990860da23e7c84106d103ee3f180fa8f971f9407d408d8f9602323d5c7cf011900163d580048f671ecc00247b58f6a0012a25c62b00ca129420a54498c6e107a9eec06527b90ca61f4832898430fa461053a183464e820d8c60103614dee032937aa67f0fac99f478f8efa1e3a9a8c5b526a11ec61f387b0a64b068c992533b87ce4cea083c16b020d1bae3bf86ea88eb0fac23a41c78346071a202c3e70809102e1f3840a8ce71e04339478b8efa1e2a3c4c77d0f1110961f48424859f06a4167450587da14120c7c169031d1e463be8790880f0f9c203440387ce100aa06c63b28194bb603c92eca6370f9c98d52b98b4e4ae2a23c05f00ca42baa22c48f080d510e1be83770645510627c8548a84b1a9434c42e980d250120e9c61f033a50940e9425785d20e22128c25106de095aa1fc44b261950f631d930ca87701b4044543980da4c32a1bc11b286b0064057543380da2e1e31b930c863b0c740c48142902b187440a8b8727491fe63fc8369114a210a9f2c0fd286521860c380ce903b211c40e4815833a0f8440a886103a64f9420b5433863e0522139c03d26c109be139826ea863019c044542f8012034a9b6c19d04c61ac49b6542da6d61922a15c6df0e9550a6396876ca84f1d649be9425a6d6192a999c0692665220646e88808fe71fcc1e75423a6b2161408185048a4303fc2c2451b8a42146aa10c19d04d207421fac3df07e94f560ce81d285d7067430f82ea91570674455826927a9507e06d808283cb01d40d2831f03c915460ce8550a83b187c9ec541b8bf618643588648a8331b0c326541781ce020a9edd3db110150562fc875b2749504e03c92eea8230d3c0cc53918f0a376a3e4c7c927221922a07d3910f914fbe2fb86bb0c9115162a293eea81b0fa403b8547084923661e58192917f236445f48d18c06143437f48c591a223129fbc2350bfe12049fb540b90560a7aa04c42901114ff60ce93fca80f061c0a254058082022241fc8e5107e0da29f4c63127d14f660ce93d8a8071b7c3a048ab8c4612b420a4731860e4f72211c3e90c621144211452f8e6222ac40e452d8a5a15ac2975401807a0222204c3e708114ffe2bd85750a914ff60e882a1105720ac40a53fb86de09ea9fcc03b01110bae18381d284df)) (q (ReplayFast.packedGroup 6 0x13d43f254cf83ae0c9aa66d44304f9532e3ca8d84a9931bec17041078a02041aa63c3a7111953162b5854ca98750349548322a9830efc1c454bf8dca141241cc80504d920a63e78839062120164028828a97b52d49628176a977075c13e54b990464a440bb54b7843a0a3411e54b58d02165c3c354b386c20b82a58c663043152be2348484a95b1c443c854ab8aba144a2eac7b30ba952a61d69494a94f06dc17c54a58e761532a51c2c305f952863dd84b4a93f15d424c549d83ba0c82a4dc3ad293316843c8549790762002a4ac5a11119524e3078406a9231fec44341858b6a030c0c2548f836e0beaa46c4f90a95522e23484b49adf18d46b754898c6a1d02a43c63b083d52160878172a9070ddc12754818abe12125d0c681174151fe1e0828085ab04cc189423f85aa08faa3ed473090551ee1ca8591014651e608a8176a8ef51cc0bb5475a8da0552a39c8710fed51c631d9438a8df11d42c248df91be21c4242546d8fbe1fa28b1c1d704f53eee03b84209f4f1f74401405580aa3eec03280631f4d3eee02a8fbb00c23eaa02ac05500ae01648b1485b88a2216aa35c62b03a1202e9da80e71015469e03891a6a8d301cc5c346038a1a180a448c531060a2242a2ac61328a930663648c18a8cf0e24371c6e3059d51960238404a8c7020c3e388b728c31b0c9d8545f8bfa4ed2a2ec613009a102aa2dc61d086a00ac2fe9452903b1a9440e545981fe1412a2bc5e90bb21c9aa0fc02700a6507aa2ac04d0811514e3e48082a8a34b5c1f9544f89121612957c491255d4fd603793f4a89b182c22988989d6b012c75a4899808e2262a25c59109ea12144388840a833182ca0c45518c4a1542a1bc2d9286d511e03b9302a88b181c1f9541d8c625072a1bc605036550be2378672a84f0b0c192542380de46aa430c06f10c150762268c20a833112420353ed8b7a06629e2d42f01114ede1f992d70c914ed6018823126c54db601b82d703654d7e030830727a94d763618646a64f220c42152ef8ad21532974c3a925794b7e98b88b10c914b36032862b0aa14ac621491b4a38700fc04451c1807e09428dac60726c64b7c1fa51b386ee094a211c06d084546c698b81b2a35b113c044449d90720c4a24bc4970ada12728d5c62b00ca1a7c9f681d0a34f09e48cec63925fd45761e38324a2b3140c373810680b7187445888af10b24d949ae84c1082900be85b805b03f2016c0fa802ea08f0efc1ed402fa2b200bc8ce805f23921294214904722b9468616182f8a2b345648df519f844e17ca8cec1f100b5466e292840aa2bb46a48ae91caa33318742fd93c4a2bb18748ce515980b601ac977515587464ea28a9c635264d43f638b8526a17317fc0458033046a02a497483f2a16b149c09050af88f64d72823d1cb0ec246d275bc5b90b89344e2de819497db2fb40978d129adf4b243a54d6d8b421e2269bc63725e10bae03082ea95d71f943f8405b805e10a402d8451041646848e490b723522bac8df405b80b6472a683c59d0a512bae02e935e819316742c2405ba16e4724017805b08520324575802f085247248d48d0727c90326214844b01924682575d19f094a4db2064c61f235246e49f286c52831016e8e590b715d600bc8e491a1040e34dc8da805b08520c1c06491b89a6f081c214844b236a016c1758d079036218ca2591be95d742dc8ad8aeb005e472c8d08429239210648df944b26ca22bc8e685f70d721922575c207005e0214214844b236a47248e591a100ba187c8dc85fb01920c1419c81490c9603f44588aeb21fe216401b935c999f167c2494aeb88f64732064c5fb0ec2074a017d0b723920324017806b255207c48df84a515d646a2574c5f90ebe192a567c033276920763b0864c805f00bc85b430387b60db4190402f8606032401791c9159e2072301c60307e920761068ae9094a42e440e919915d70394572481d80be207485a91a295d3083442d9159233e469c8d9805b01ca42ba567c20b060522469ea93cf082d1d1e0998416860742dc57680c9005e47241818747094a46fa3a3cacf00b6084457280e52356469c8cc861d11564deca258891235a0c149b291b1115e18d43a391af0bf21b0432448e9811623a2567d159094a4552181caed019200bc8e4820722a6016c18184a51d6e47048cf91b30c3e0bac183869f115e2b3c26691c2959f2ba45678131064e2a2c31a83c70642063c16585b90e822bac3a684c90c990c0e10380c9005e47245728303007602240088d6d0266341c82383c70642063c16185b9199e35bc2708d71056e0acc69b88d7067643f49bd919aa1fb46cc0a790fca08f064c15880ae8607037c1819047216a410a8a9c207239245648ae915322ae1294a25937b26ca22bc19c86c10c9947161b5832aa15f0c1c85751bb808246de3058406a15f469c13086c7079a4eda20cc61f0c564702064d1c90832032485b441980d64aa40fc92cc819347240648aed041a4b32064d1c9005e42bc966820b235203948ad805b236a46fc25291a10c561cc4064881b10c604c420c50afa15e4696020943aa173017c85c9152a33b1b1420a93c30c9945568a9805d22b242e640e9154a16b0c1c9bd50b38ae61712858c62f0ec6500a857d2b100da4a3c8dc84372395400640385668c9f101c202860f0a55193632785c70c99) (q (ReplayFast.packedGroup 6 0x5a47598481181a09940678e4482bf03641b8838304a6160c0b5857102da4c8c01f849b02be3c9c7208e0d090208d40738a9e82bf15c42c1816d02d64c8c24d80d906e20e0c12986ab009200fc0b6816b264600940de8e33046a057c6fe8e7901ce147c76385ed84c6189402b829f1056074228fc16d02d64c8c0f481531e05057e11a84810bfe22546068b391836230c131885d07e60fdc08a8e711bea07b421d8e8881b30dc41c182530b0605ac1bc857102da057c28f81a303564c8c2f6802309360fa406c87c3046a38947208e291c5a387446a827d0d56098c71b89a9040a19946f8842f13491f0e1f485710b06126c1c183791c7a3db47918f3b0f8609f476b8263134e028c49847c38c4600cc0f581ed1c123d94073842f00b2020c358940f276103661b8838304a6147c0b6816b0346008c2b885832646126c4bb892f131a0dc41c182530ae2160c0b6816b0a3e4c8c24d81a3004617b40d5815f06f2389413e80d88a3f057c1b8838304a605ac1bc816d0f86147c4d588f904fa06944d18022931b540471e48f9935605b40b494ff01b23db413280cf1cc10366a7f816d02d203640b5816d131a069401183e711f126ae4d594fd1c79147e3e1815f06e20e0c129858302d60de42b8816d09360f9c01181a504fa26244c694ff1356147c71e49ab846208d475e498d931a09941308eda931b160c2bc85710afe391c1318e62931305b40b480d88f87057c1b8838304a6160c0b583790ae205b40b48ef71c423bec75687c3046e126c1f38023034a09f476194ff04d20364725415f86e20e0c129858302d615c40b6816902be3bdc71085ed1d5a08dc3e1849b07ce008c0d285e712b23b0c56781b11dd2202431580650d3e074412c80d91312030c72547c39d5a08dc0b5816d12ee11fc2408eed1dca0f9c01181a50bbe37bc20345ed9c423bdc1b8838304a6160c0b5857102da068c991802309363b942408987127e0274484451f9c3a384c70c8261046653fa0afc15f06e20e0c129851f02d605b42f68233046a38640d18023046a05b40b582331c324c8c2b88583093638741c1837925aa09ec70987c304c21a044d347c39c3a0e0c1b883790ae209ec7098261111a26aa2f6c3710706094c28f815f0bda15c42c1849b25aa1f0a4bbc16b02da26144c3802292b7256c23f847b1c51256e71884811e351f0e1c1816b06f205b40b4827b29fe23e4011898912b21f0c4c248f982d226344c3895b0f87030c72784811c2517b61b8838304a6147c2c1816b0ae205b41f393230046262449685ed1bde12644c288f50982027c71845ed86e20e0c129816d02d60f9c01185df02be147c2c183790ae2101c24c88f90bda387496a94ef0f86384a47cc16d02d64c8c75592d502da05ac1f3802326460de4a778e450f870984a7f45ed82da05ac1f380230bbe101c23b816912b226242f685e706f218040d8880d262e230445887c325aa53bc34e94ff0d4a139c061868b0d0e264c72e85cd0f2a191a3e1c5ed0bce0e0c1bc86c90d3a4b5413d415f86e20e0c129851f0b0605ac2b8816d1c7a3b5c0af80230346177c2f385ed1d7a08c44bb8f23159e3cec47c840709321f0c40b931728be3d94364869891f3068c71e83710706094c2c1857111f2261424c8def88a6115410948f991f224b2567d30d08961124109497786e20e0c12981a31d7a38f4118892d0b0615c41f7849b130a23e604f88f48f8705b40b4862b00ca23e20afc3710706094c28f8ed71c7a1a340b6816907ce0fa47918f3b006618ac032815f1d7a08c4303936312ee20220afced707d23cec032862b07ce3c8c019816d02d2057c7b282051c12039c21780830f8625de34f88f9a7b223e20afced707d23cec032862b07ce3c8c0198def0706057c1bc842d0bf64f5c42e886307ea0fcc5678415082e164423c84f50b621f8c43c84b50176098413d8931014625da9ebc0650c5605b40b4881b27ca23e60e893d71cc1147e2c1816b0ae205b40d2802307ce0fa424d851f1c7a3c8c79d803311f23af40f581ed1c123d94073843b00b21874a3148f98462540a28fc5710b060f9c24d83e91c4a08cc300898711f238a471680392a0a38dc35d861d085a4b7c28f55058ae2160c1f3849b0466261c47c8e2908f6541471848f9846624bc04f88f8aa0b1b2435f899691f308cc47c4e2587d20f9c71282352a07261c4979501813e23e2712c16b1c5238b470c85ff03d207ac0f68e251be238dc016843b0d76187432488b110b20fd42838153023a385246ace411c7a17dc1b8838304a638840b5837902da387413e826329fe08cc70c81a32646008c71483e91c5a019421688d4a9ff05ac0b6897712ea008aa7ec2331c3153ee098817e8f1b16941d5878ca9f3028c0ba54f787da0fa42a554f5897a162c051817528e65392a79c5bb0e7605042a654f18f0219bc2c254ef834e069413d54ed8b1e5212a75c139027e008aa74c2f729ad539e1f383eb092553962c594ae8e371c2438d85f2a9c716ac6ac54e18bc6175c39354df8b1e536aa6ec7e1114d0d76329841b08b509062bd85750a9908ee120835d0475536e1cd809d02e9491e9238fe3085e4972a6cc23305c552d627a851291bf165c46f94b4a9a70e3c14494d2a9af18440e354d58cc61dc2141c6ed0a2509fe141837704fd534e10e823ca9a3) (ReplayFast.packedGroup 6 0x203294dd29b079d5116232845b00da4bc2a16c3f90925503e05f85b50305502e0509407898252ba9a3c681268d4fce05080f2a7b31a849ea53d78b66060a9dfc0bd274304bc0be53798f2e375a9b7c1350b6606029b6c59b29b5078e2f9935b03c60c8a9adc7350e7217ca9a3c0a104794c8e25c807b01ed4aee4238822a33746648cd52a98cc21dc28aec2c322b948e60db8218a3770ea415481c5236b087c127519b855a1b4a8ccc6950d2e17ca02dc42b00b53c5e2d38f169673187c59c5163873653d285cc5890a253db621691989d970aa47654e4f8bf2393a725c6051c95262614789889ecb12f4a724f5f8b6653ea7adc5a709353d361cb94849e930ea4a474f4580de501a79dc03923691dee02e93d881f7059407d466d8ef619b23e5c1650f951eae0b387aa811b059c04647cd82ce1f3279bc39b1e0d1c461d587109d130e7c7444f2f80725112313c06528d5180e01b860280c7018c3134f27a6f21d443ac92389caf183c72b4f23874e5252790c457237501e603c92a89e3701349d04f178efa12249b7888c9e0f1664a7c4f038b321fcca7c4efb8b2604441cf81729def075c9cd4ef18b3e3bb627385c49dd30e3c14a83ce9dcb1654a6d4e618b32398276dc06704fd3b5e76585f30efe0b1c9534ecb83b61a5c9684ec79c6a38cc2c24ec3a68e060275ec1831f4e03d275dc5b30262060275cc29911b93ace95d83da9d5b0f148b14e9788d216442b347118e221e2a744c59b02e93a0625c80f29cfb13640794e798b7a065a730c09f02e91de63bc877b0f59397602b93be9caf012c8cd4e53a1d21d6c8714e4f8c361d443254e4b85ba06ca723c007261939160fd82fc9c8350b40e84e3d860e074a718c6350d4522ae03288aa9c5b00e430393629c5301c49c04e259c4a10bc21c8f2e9c4b3c5c2198f1a9c43181c9b64e1d822604445394e13800e4b523a3c69f26ca1d1c9ee43f38bf60fca706c2590d45382601e811c958710342304a97952e028c5614dfd8d424d8a6fac047091e4e0a6f9c38306e205b405880b5008a093a6f8c03b016137be2c1857102da02d405780470925303602b8082967317dc3244b3196262b843d18b1c954b212c1e74a81954a2a0256dc16903251f0e0b48194853f1f0c14f4acf84c6502c2a8447988f21f92556ce33155a3bc40738e02955b3bc400180671c66037472c49e5879a2792537c09f017e384a4d5c09f142126a62259468934f2b8c53c80a31539269638086ea931b0dc41bc83da926324c44c48a9b051a2b6a4c4c28905222a8a498ca9512622ae24bbc34f023d24c614b8aac81534d6c05448f9809253a247bce03105b3c742178f32901718dc34c47c980b2516a28fc04b2751112602c841686ff05ac024811c86331c3c3c8415f82d605b49f9400380063bc206cca9d166e027c61e40039eae03641b8838304a6000c2bf8571008200f42948583093638cc11a815f0902310c74181111671057e0208f1c818f1b2427640038006380a002c08b01ba02a2001ce3302be036401283710706094c073800306fe031c00280a525aa3972052c0590d7617dc21a861d28a5001602c83e101ce08d4012808b06321124790804d00963aec744819b0362202440680050fa2042c052444981ce10bc47c43198d7617dc21a861d0f92507a063c0250892039c11a8f370d76031c40b882d053e096428f804b1cfa262472993e51d9605340a9863925fe3a5c18c8f068a3f160c2b8849b0a3e3c5a063c5f70b0605ac2bc85710afe05b442c93170362031c9918f17090210ec1f9444981ce160c2b88637261a10a4223849b08924b5411a851f1c9d112607388f91e390dfe00180e7046a03641b8838304a6160c2b88499134e11fc4ad8f49009a1aec8e4819b28be2024406882f053e09644c48e5700a623da001c23502be036401283710706094c2c1857106fe24c40d5819b0c024ed44048977131a126400183e100b2202c21784331e363d3402583011d020b745988c1b0136042c00240038b0615c424c8601276a20343e888090336039c11a802506e20e0c12984490852000c47bc025153e29bc47b847f12b6026c025800502163a02001c00300a602a423f89a4889318049da88110f8e20343e880e7046a202ca0f8003015211fc4ad8e571e5e1124a34498d9262057c06c86c90ae20dc44bb8791046a0e0c1298f5f0d7e1e1463249778c024ed440687d10c5a039c11a802506e20e0c12983790c1226340548003101610a44d386c90cd21da41ed89771e15269e073823506e20e0c12985830ae2126454f498d86e20e0c129847f046a26347a249a59cae51a4797498d8d921afc63349778d7e0f3461a4931846a03641b8838304a6160c0b5857102da3ae49918049037a080c24d893109023c0c0a98e7892632ce460d892f821e3a0a47cc4812171230e461885d07e51f0e98b882c8a3f120454f415f87060de40af92d50501057e0af8eb91c66147c0af8f5b0d5626ac0b681690362203441787c311f2033c6f948f99c66057c07389ab06e20e0c1298aa891ab015c2a8451f81b2057c7ad89ab0a3e386430086ab004a05a49b1880d105e2624709826511b20a7228fc5710b060364020849b06e20e0c129815f1eb61aac4d5816d02d2147c0d8880d118220bc44a87c3019e393a3e1c26501ba0a7a28fc04102da)))) (q (q (ReplayFast.packedGroup 6 0x57463048728ab9f166c7a655cd8e261dcaae5c3970b2a04540b95497807a046a9b7c3bb26dd33d62eb872296b31fd441982de937f04d42d98313292e06024dec2af25ed09b667a89bd137e2d6465e8c6f183e09b466f55c9857a166c0878f4d2b8f4b6c17048e191c24a447a655c58e2617caaacc59b073e556474455c3889e152aae0c01b001a02c2adfc3ed07ce149a722ce45060156f63328218a5c318e434c451783320d3c28b4fc99f8a1b047e44705800e047228bc51707821c141d592e0ab77436c83f80db1fc136a617e804905f5361e27790591b0e36a46cb55b98022001c05955b787824b82adac01d001e02ba08cc40102324bd2ad9d3af01114d069d793608e0b1c14ad98517055a4d02ad9c7050556145a382d5b31ab60d4c38255b3869e1c1294ec27d04fe089494e55b189f256be1fc92f48edb19443b655ad834e069413e55aba3ea468c11b90569c530a04714827cab53019c9c0471583b609fa382d5a90331078e16187150e0a078a13bc277273504f605f84cd254e569209bc13d026e008aad4c5172b4f0e8c97b55a58776503aa2fc77f28bd555e1d594aca643168c9904d5b9ab637627c4d5571f12036c0719058aa6f044480e5393813a4e4aa08c0bb2a6d145ea08851685ab1cbc16a48258a021612135d299104a05f4135812703920c82ad1c66701115686400959f8fd60562a9ac3c72a6956762539006ab1f0be430882fcab171bb43b95379878e0c8a6add3791ab552761e3949cab070874ac753f389824fca97ec5970cf21e1a652c8b10c8d211e108821900d64bfa33fc8470909145e33f83ab0a2e1e2a62fd501047919fe33f8b9c98b70504aaf4b9b866a0f3a33fc67f03312d2603781428cff329c1d185172b064bf462d867f05860bec17e81ab0212329462f8b9b07362d22652cc5b073e4a943fb882118c2027410e82388cff329c97e83a30a2e32946ec821d013a0e6cac18c5b02c21ddc9b687f10fee208411c889b0356349c17d83b90cfd2d2610e8b4902dd56262dd818eaa3f0f0cac4485d8cc21dca375d51f1ab5145e0cc8b9d0dd61c74376958305a2329cace8c612b1602741cd821d05161fdc3fa87dd1042220c07980ef047a08e401580810c0206cc408885d2b3e36f42ca8516ab3f11ec79745178222145aacec0c11b55124e2d18492ab37137c07b55998fea1fac0ab46eb973a376437592fd194a027410e958318b64db43fb88212b2f226c6ea52fd856e4bf2acac5bb0282063a97ec19507864bf2ac9c63b0e851bae0ca83c307461bb4ac195890dd556461dc8d2aab1f1a3c41c558d89822372ac5cee51b79562615b83da994b560c6304ca18c7a1d0a62dc2930516316a608c6630db52d26a8082388dd732945a48c1119421bac2cd839f0cf655663fd9558aaa30274aa855878c121b425cdcc5f013a2e6a11dc7f7104208eaa8fd51f1bad561626080c101e5560eabb81988edb18f43b64ec389ea16cc7615581843e0a94127557f95f203daa36d46d02b955ee2ca957aaafb16541c8957b822205caabcc06700d609eaabbc3a92aeb0ac4ab9c34f2ac7558c1ed5571a9060f6aab7c111296955b61e082a707b555ae2f285eb0d3155a604f8170aacf0e7c730555daaba2002ab2c39f2549558e1e18194858f13fc3998705058d53a605f94e8aac310b47ed555f85860c82aaec7eb02b5556e26c8484aab3238c3c34f899f12401407490c0aaaf3e247bf80df1f8955563ef8e88aaa7002406755519d122be4077554fa92252d2a3ac39f28ea4a92173c2e70711553641b87f0aa9718dc2a7554980d20522aa3c03b0499551682d8fc701b6430aaa1d21724261a9c90a55418852192aa9fc219042201ac9c5519d84320844035919caa7b00f417f553b87960662a9cc1df0645527609e949caa6f049c0c755358e7605041925533818254c626380f48d17042434548cd919a1bfa162c2c505f554be1be8300aa5b0eac3c7468b813205ba344c7f302dd172634585c90d1154ae31a874aaa531f643ed88770fbe12d42ac8174aa4f0acc0db8250aa4b1334a924da9898236a2a92d40f017e4a9aa91c23d0cfa1e3c6cc5521a7c23982a8fc7a11ba9547604f8c48aa3713e4a785519899a03caa8bc3911cc13a0605d8e80aa2b075c1915513876e503aa88c6670ee5543e2b5857b0935543633186d2aa17120490f55098ad2527aa7fc37505f14ad63c08223071107161d481c50e2a0bea428c85101e94a9e95a8802904703cc3dec7bd10451bae608936d16911a46a7f8c288cff0aec41f45d5877a060a24fc16b058a4a9a15fc0cd0dd509b606083b9043a0a2c1ce877702c2166c04e88dd26da1fc43fb8825107e1f74410826b04da0afc16080ef047a08e431281cb0d22127c33f802b011a17529ebc0bd077a4f5aa83c07101a5541604e936d29a7534ca80c8210fed53fe9b68b6499132d247308c888387070c9c254fd8e420bf2a7dc5b526a550b62d1942ca817165c340940aa9f304cc0ac54f580860472a77c0991d11467e1be836f0706467aa74c4cd01e91bae0658022858f0b1c3754839a6a20ef441c4edb80d63b6aa72d445000e0104978846290a31ef4428548f844a0a126f7c5710b0637bc24c5485808e11928cfd2c1233e0e22a35c6650da5518e33286daa8bf0b1c1c4545b87ce0fa422d54539182) (ReplayFast.packedGroup 6 0x41a2b0dc03b270937560048dd4ac33002400380d0ac2f006400980ceac2b1c343c5410182021b9e37382ce937f0eec4df521b8d6e1e1490d5479872e1654a3c4cdf825e337ab09c09f2afe3982b08c0bd1d79583e2dd93c0ac1b1cec0a2560b874e36ae1df8daaac130af48ce5607874e0c62b02c38d05c1580e16495eeac031ccc27f8548abff56e49fc431184b60c429b3c63b26cd57f601f9360abf7134c07b55f9822652d2afbc21d072a1f3aafac3990f0d57ce2f193c6abe323e410a55ef869a3bda3dec7bd047957b641882e0abd70cc417055e98cae1dc2af3c73b0edd57969ac8728abc707a41264ca78372329aa90d521281d57861d68388abbb0d341915595837609428cec397233a572aac8d3e127ad532604a8474a5b7006400980d2a5730cc41894d99a5b63d325acc397021e2d647a64d2b8086046a653c0ad049906b60d6819898c30e5cae592db299106b60d6819498bb1ba428082ce835b329c0d682a5074a0f0463095230efa145c67b8b9d072e087c0b495950712317415d810f1a56366473087f510660b7c0d595809a570e5c95c82530dda0264ac84c618a2e33dc1d28b9d2b2a34ac198953318c1576e1658322abb30a940eb83c525a150ae3b8942b0ee5568ead1820e859b1dfc1668388ab8f006400580b0ab3f006405855978372084aacac3a5054a52daa80c3a52a6539f61498e7ca9b337d42944ca7994e0652952c3ad0f1d329e65381989baf068c0d282109ba71cec3b84dab86960f6a18cc5a50631329eaee8ca71739361e23484c10969329e0d683a50562374c1e18d872a4631741158397254a329c6958dd71b56366415e810f018239842cc809f08d213043fb87f50fba21c441980f109060b8416f80810df23cea952c1ad074a1e3a8cec1152b8d3d6e0dc80ad04a13c1e28e811e9b0f145c6c38cf69ba706b46dec2b11b770e94a5b4d87973a06b415883a5296e0f0c1ed8355065a318608783971bb2576496d92a4835b06b46304d29874e52da053c3e1014d349e94c8d2899e70f9c1f595b51eb531be3ef816e8acb006c00680ae86cf169ca80426d89ca518a116c211233a085a0d6c199173a09b4637851719e6349c67b83a7137a0cb404e839b2baa1fd44199533035a375c087836107360b8437686f90f2216946de41ad873602741d3878f2baa1fd441987f710e226f419686a507961e0ca99822d0aca0d9c2ad8d991bae1ea408788e71b0e0b8416f8859090e121430286f9035a134c1fa422d855e0e9ca5b839b013a1e3caea87f510661fdc43887f1137a0cb4087809d073605846c38dbb057a08b26ddcd0f1a2a365e2cc94069b0f08cc3c586ed05c5349e13683a719e61e3c05a8c6f0a2e33dc1d382af013a145ca6c4cf3873631bc1e0826d074e145caca8d87050e0a64a5b83db19e6365c6939533065a3c1c15e8dd30fea043c41982e10dda1be43c885a51b75361e1368c6f2b2a02d404e82ab1b0d56561e083a7013a0e6c28b85a70f221bb467b82ab296e0f6c695832d057a043cac8d5c702dd56361d3953387820aaca91c35507b5547e1d38790aa031c343c44c6f98de0652a5bc3bf06920f6aa21c6f905c14e4e31885f2a6471c3c3c44dd5800e034a637cc6f033133a605d8ca3878e565264bc0c12b193226a5b95011e0d31be6308b9d04da0e9c3c780b50a2e0e6c6ea832d264633a46378c8906aa0d243fa810f194631dc41982bd05c21bb437c87910b4a325a674d393074e145c14594432a3e04449a18ce8aa3f145c1d39393051653660879443a03a047c9a1c5a511194c8e1ec8dd584da0e9ca8f8b9d04da329c04e8517051633dc1d3821d07363754087816f0fee2084a9142d385a608e2053c065014e189a694c8491dd12cf659e8eac99bf0eec41b9299062205f40e480bb04f5334e05f8f5e967b0df477b426d84da065244dd59f0fe909b613681988d230ecc774426d84da3762116c2df045a20fa136c26d11362e74630936d0fea20cc04e8b3d0a2e1a449a182b719a6328c63786f7067e043ca6c95d299a74db43fb88210fba02741ce8517051634a4332932319a60204a998cdea6470a2c04e8517021e574c19f8dd6913709b459e869111362e728cec03f29ad1a461e186909137318459e889b056e0e7404e936d0fee1f744108663194e34a6145821d264608e244dcc6126da1fdc410809d194e0a2c10e959686cb075ca218365299d1a4615583db06da0dbc77b8365830e3ab2136cc6106ca145c1368d2906ca2cf4ac8839d18ee2d94348828b043a02743fb8821113608e469381ab0cc60adc8ce86d29a5356446948b65067e576aac8c2bd06ca329cac8821d173a0e743bb81610ff24db21b2cc6106ca577628b8cf686cb2e741b283311a554c8e0d586db264608621b2d5dd167a0aac1b2809d0a2e043cae982991ba9577e116836886cb0aac9b687f510661fdc410809d0a2e198c08795df2ba60d94a6cc39d29b255621b2c365073a1e1411f55dfa6da1fd4419839d021e562c17055dd8a2e33dcaee8c5d86620cfc6944b3d865a0d541a495dd0a2e2cf46148c1f18ba0e5cae7810f057a1bdcae355dd8a2e33dc5ce95db873a4db43fa88332bb334ac6eb82bd0dee043c1704f81881e3e02a3ac10f28e9575e3068250abab043c0b7426b877a09aaae9d05711ae4422a64c1152991)) (q (ReplayFast.packedGroup 6 0x26062fe905520a208cc30e92df035d1de627384e90d4a1de482a9013209612ac98d85fb20e91de635285f70ef2414480584ab80ba12aa3bcd00f0bee1a9402f90530957098472040a589d250cc27380b502ee1b2435280a503d6260483c90490c3a0f8405a84b9033617f432488b1115e216498b93650ef206bc1198e3b2026017c9f88417095212ac53c803907ea512c7974a7980d6501483a41af987a2cdc61f81af26c638b42348599072e00d4a3b8482930307ac83c842d211641cc0208407080a183c0fa859d0f121dcc84787850eb631a4481c233209105de366905a814b01ac13c93c48053139c05a86cd20b631ec27380b50d921b3427484b90d1a1a944818aaf15aa01ec05a8981153a2b945718a7908d20e6c109931b005200b4052908a80531664241907510ea02943fd802902ed2606070861d00b20f8484590530bee2ce472088af05164d9461f898111852b5627386c9158302d48444aaf886a4222481c4e7016a1b24274890320f218dc5c3841f0022001c99f9089087616dc8398e351c661014203851b120b183cb55490398f601ec27380b50d921b3427484b90d4a30bc4818905153a2b945718a7908d241143408aef0b422234791878906d60dbc1d58ad515820a2455782130d2a1a5c13d88f9269a51a4811811515cd41162cc848510ea1fec79b4c2f81c230bc83e9469202530be03d8c2f28d259d2617c0e120a241ec80580570bee390412c828b051e03540c88c2e98f7139c05a84e9260241e427386cd016a416c27484e70d9a1b2405a86a5211210d430e805907c201ec25c868d208a038484585f70c9222bc9b293f10892260414a828b2cea13a413c80d5032231ea4c0c5b10c9222bc4c08c3d166e1de423485991b0e058443c87df10de1f8cab4848309ea4fda822c4350d4a1f2454e8ae32da607a482580a50d0200b40148aef208a40642d08eb50f115b4e21a8ae300f6086498d96d315aa5b54052802d079a418ab6ac3cd20d55b4e21a8f2315de1a0484556d189ce02d47c256cf86a226f2b66d6cd162e1a0457b56cd8cfa19ec57d56cb8bf610b49d256c98c5a18e410955838c3e192aa56c7632739390630f8e40a76b044444d957a9023030cac147d387561684a5647d1825e4d4c19895a0836b181c0da45c78b861612002c031046200143e887d30b8e20449da47d18ef600143e8881890570194131855110560a72b63c6a10e61505e39d8142a6ef009ca0b48c38c564dda019c4810066230c44a56c5a4ce1e149355231a39248c4b61c2dd22395b061b5836d281a01e419056bf8b3a149ab5ec42f2371363662886811b195aee2db948cace30e8cb3883daad73168c29341b5836a0fda382c0130e0955c61d29570ad6f0ddc1ed56b5a4a61e1492756b39fda1e147f856b182e25abe43d85bea79b167c9e685c4ad5b0e9c3c546218c421a4a9edc5890b564f6ca5a56ab8b3a4a820c0d56527c20602b54cf4d27c23aeab53c3a70f1d5a96318841ead470ad436955698b3255a261cc391187158561d696149c9700d472554ed872e53b2b50c38306e2094ab4fc02b2391205603288149e070e6c78154c380ee530a166c16b05995a7639d8548ad370ed41d98c78ad332d1cb2696979faa10dc7f5563f85f63ad417c50bba3d642ec8738263218547ae8f5963f23a55a5600c811cad270e6c0ba432586d60c9261cc39b18715a46307840aad1f0edc75d568d80ea4e622eac0bd0ba95a2e636956716895a267c480e101ba03947c1568781da03ac7bc568580ee1092b41c011000e02bab40c63f0be559fe07580e501da3de2b3ec047080d59e6b3c920aaa8b5514b3ad6751f1e039c807567b845219cab20d6412cf203b47c75679ac82436ab3bcb472ccf3f54b338feaaceb03740708f84ace715ec2b6852aace30dd41b582faacdf03fc08e5669834659a20e1c3a9049e070c1294c39873e30e2b36c43b248959ae2c788dcacbb098cb2e5453a8a61a125a3cb47249a10bc9325669834e093ab33c42d1fb92d1e21a843b247d133e57e84cf15e12cd69d892d707e52cbe5a38b35051e2cba5a3c29505162d1ab32c2330462420ab31d31b08061ec430782feac733cd471a8e051eb258e47aa56618c12183417d565f81d63e12b2ec62527f9596e3058408acb32ddc6a2809f15c159462c7858b0b122e02590c1a32ca125d604f8b2091f725d447d828911e925d614a828f12e9595e98d852905ee149ab2ac009000e033ab29c58d0b1e16245ca550baa1648b2b28c1a5041d593e3ef8f36ac9b496c93884351fc1256e4ad8f56ac970dd41b5830096870e441c7839316852c9e050809d164d59263078720ac8f027c59a5645851631f2b21c1511fc1590607080e51fc147ae132826123d558fe1349216ac7b178c2eb8720ac77416c11b91a8ac73009c07380a4ac6f47cc7e38153222153f617e86df2b1e53f2b1ad16b1f8e053488848df8d020e7446f5633ab964f849b755c58e065712b18c5ef0bba1c9a991c5a5264508ee051867d04763cda644c0a30cfa3222080c1690202063ab17c1312b423aeab16c6f923390c5e1c4831704f558ae098955cac530ce40ad56278c221c8ab12d0cd0eba43a2b11c349069e0b3ab10c5f3001e071aaa9c0672aa60222080c1010711587eb0b8b48a1db1ab435490ec82030c6c080561d8d6e) (q (ReplayFast.packedGroup 6 0xc8400081cf14f2072c02a877f15562abc7038df91c2237fc18387430bf61d340e94aaf82a22aae3bf8ea11d523a6474a881d0e961d0c298874d082e4f0cb6541cf8002073c6fc89a982a23a3a0e7c001039e18d470888ad82a23aa20e7c00100aa017c0ff838106f60c8432081cf060e3a7a0e7c5770afa152c0e788ac916717dc3538646915b000474c81511c010a863c285c8839f1d143a6861727aa1a7c45781ff000222cc45686a5039e000432682a091671d346fb8ea11d4a10d499a48ad915a054470748ad9a5e1ab4150c1511c0d073e7aa84351c09017e1c0837b064200041c285770afa068c10b860d00be0a84316863104fa154c0e78f151dc23c047548f75060e22ca0e7c37b07020c840e788ad070a0dec13e8eeb1d9a3cfc461c3091167098c63c48ad870a0dec13e88b31d1e0c2c45648b3861222cc7528c7904c63a42459c309115b14cc69241cf870a0dec13e838106423b8c7628e931e123c441878533039d1a6e18487571a650a860d18001042e18343c0877f0be60e041bd83211e1a3b4c74f830713c1072e7028f35085e3c7a02fc7810efe15dc317874b29ee17ca000c1eb03fa080400084290d36017c0e5947107020dec190877f0aee15f440e854b0e8a1d2c3a686351e1a3cd47698ef31eba3d6415086b10bee22e2150c0650e623a442a88ea4839b1d349ae41cb8d3608040fe81eb039620740e68f34839f098c63a41cd9da63bcc7868f631eb201943ac937d0bee1aec45c41cb800201b421491c281f31e04572405f800210a4afe4001840a000402f80f91e71017e000820515821a7c1008f0f03d63b540fe8ef500be3a849b280650c56189c9ee88c30aa21dec12c8305039e14c49e48f6881f300041028ac10d3e080478781eb1daa07f477a805f1d421dfc07c8e5f04c201743bd81cd26fa185c18288ad1ed503e610281eb03fa08040008ef515821a7c7878ed500be3a8421388b280bf1e04030935f060e154430b81cd1c1a3da2000cac10d3e08040fe87811de600040e5861f1d3e01849af93ab03a215447888f1504b238c2000c1eb03fa080477980f91162216400086170c3e017c40e400183fa2b04779869f0efe00040e593e503a24f5412c8305039e0a8431d88ad8a8e1d2a150d3650d3e15449ea830503a209649f285810efe15dc2b7857d05421d2c31a88bb1cc50a862988417117639520e7c3050402073c45d8e4c839f2b0434f937d117639a20e5c1eb1da5017e0f583e9007e1e043bf856f0afa068c53c85f31d9218440df8edf0c062abc739400183d607f45608ef30d3e1dfc0e580010c76151c3a583051da64f940e78259115a396a000c00100ca3cd2000c1eb0402072c00081fd1de603e44588859070a0dec150827d0c6a29e476483f30c6a29e47648ecd00be392403481872702387c2408ed885433b3402f93151c91072e0f581fd04022b04779869f03960a844d48ecd00be39224d4d3e500ca3952150c38106f60a820e5c1cb11670e041bd81eb04020a861918812839726a40f581fd04022b0477980f9116620bc34f803f070a0dec13d81cb05424f9473483091c990a867628e4905423b3c227936085431b1407283350541072e0e58ad493530e041bd81eb04020c8c00081fd15823bcc34f8781070a26a413d8aab15aa4f941318ae51cc92b563c08e4904ca2b9476e4aab839e31cc724844f1d9e039455549a987020dec0f58201064607f45608ef301f222c442c869f070a2b540e788bb04fa51a44d4844f1d923b3c8578ed895cb18dc3514ad584b20e041bd81eb04020c8c45d4ac183fa2b0477946af8d5e3bac31b8efc958307ac10088af01f21a6a557c0fd216929e63c0877f03460f9c30985f28d3708147aa40f98f0216043bf83870aee15bc0d1869b07d203e430993670be6185c31b8f0d27de1de44c0c7591ec51de699c8f6e81f31e0407c8ec51e0a187ca0d93b11e221a9440540f987d21e042c0877f070e15dc2b781a301f24d9c2f986170c6e1de47948f2d0eb24ce23bcc5fb2836192c3ac8f7481f318443bc861f1db23b7c35d80f88ef34fbc5748f708d371e043bc8981103a1a6c12c8aaf15823b2453c93b10c6a5092560cac128c23c62560c77f00ca189c40d8863118614c4a3086c30c9a23943a694891e592abe40e94611e091a6e40e869b1e0a2a749d8481d8c3a187c766469b8f022abc31a881d0d352abe55794611e592abe3ac864d153b1a9406b4a799d9a3b2477087592d9526063c0877f03460f9c30985f30c2e4fbc7ac47799e6a3d7430e86b10c9212ae2fb8f58883317ec2fc8f2a82ef5154271945c814b1a8471640298d9200a42738ac0805300a4b6884e7016a13a43529433014a05dc033940508321de483e905520ea18742fd8649095622ba3bcc5f7016a1064829861f0c9222bc83c84ab80ce46ac00480888833019ca028980835f08cc9b14177814a13a4a1984e7016a05dc36486a5035e403c4c08041080e183c20c85f5213241f482a875b0c3a22e49f24419a866260402084070c1e4c6c2fb8779207e10649f284ab2099260683c842d20e51de62fb943304662604828861f27ca205c98b8e2d0ef241ba4c0c61d085a41cc3bcc041080e183c829908f27ca12ae3ad88b8835f139c05a84e909721a943bc85fd1302187c2558649202622c41199317035d) (ReplayFast.packedGroup 6 0x1aec346866b0f5a293452189fb09d21b520b3c7751bd63c5474b80630fde056207dc77f00bd02362fc84350c3a1dfc42b885926ca22c42248e4f274a2ba42988f150e9a017e31e8740809b013476940558efe564a026c1cf02ce017c21a80550d3e22bc02681fb011a03eca0a8efe81f7059c02a869f115e017c21a80fa811b1dfc3be82ef2c4e3bcc3a688c880bf015434f88af02ce187c02681fb0efe1df404681cd07de017c17796271de61d347a388ad087a4ce202fca790c260f9c0d188c700bd023604681cd9de63c7c21d80fb8e8e3d6207cc5fb08764f9a046c4ab0c3e1dfc3be808d05de589c0e68ef2811b023407c84471dd503e60468429088e1d1c79e408d8c260e141b9856f0afa515444c852b04a60bb202fc05f087a192436286ae80bf1e042c083870aee15bc7778f311e9e4d9c31b8f511e961d44358864680ab015c0b3804d03f6015421d84351de61544456405582ce01340fd877f0efa3bcc02a82ef2c4e1d3402f808d1191017e01683f480ab015c02681fb02ce1a6c779855127ca187c9ea83051cba0964148808d00aa3dcc73380f91e8222ec02f8ea6811b015c02681fb02ce1a6c77988b70f8e4ddc457855127ca397412c8f291ca238ac047808d27563a5403780f923563c62046cf290f0238c4796405580ae01340fd81670d363bcc14888b70f8e4ddc4588859117e22d420c8e5d04b64f9430f93d507720674196877507be00b41f993e70c06142c2848c0d00aa03b4149828f0516023412282c10dba1bc4379868501f611b43d7812b0f96127207dc66d090a0da443a83a10ff605c2046c04d03f6059c34d8ef3052222dc3e3802d181a03b4458885900ae10649f385090a16180c1f983df0eb64ddc4658e5d04b615449f2861f27aa067419685d108d6192c3368675107a1bf415e8313275605643f3808d01f61eba189c1671cba01340fd8ef304b60cb430f805727aa0ee445b87c7005a303415e828f01da0f7c9bb88b10aa24f940ce877d062604ac02f87af0f9a21e4259867f06aa352a33fc77d1b6519b63f687ab02b204ac3d7464b88d619fc33642918832015c2a8861f27aa0c1472e82590c92192c352874d103a393c430802d1cba0a4c1488c0d0f8a216440a93e690c31dfc79692c31e51207606b8f72902b1df437c86f51ace0d3c67f43f58bf61dfc3be82ef0c221ca4b1385070e9a0fd496b95828d3701340fd8ef300ae15440b393e514f2397412c869b116e1f1c9bb8f5d0c6e18d440a8e551e8638bc9d5808f10c23a6240aca7902ce015c2a8869b115e3d7431a8637009a080c00093e51ec658e472d93ab011e508c74f469b80ae154453c8167009a080c34d86351eb91a6e3a380570aa229e47b786370d364a223a3c6bb16711a6e53c8e5d04b2190406b86a50eaa1932176c2ed1e35185e3558ace82cf01341018f54809b01340b38f5487034cbc7a241679e1a059c32b862f07020dec1918f630d363b4a0b3c1a30c1a05940ff86171e1a00043c0877f14f217cc79a8167085e20543a3877d14b629943c98a6a902b199c50241678efe3b2431581671e5a20543a087430a620c140e593dd279e112240acee706e60dec33383db039627920b3c1671d91185e0268f0d0002068c70381ff0c1a205453c8616902b37e46fd838506f60e04317862d0646384413e88c31c1d185e0b28e011bf21e043bf85f30c2e38440e5862b00ca1dfc40a874111221d0a40acdfb06e60dec33383db13c9185e6fc816786f60e043968309064627820b2c7810efe0fa49c9404d809a073a02ac16502ce37a40ce87b2809b013478f86171e1a01542fd843b102a22cc42c88b10c96560c40e84271dc122ce78687590bf610ec9f3850700aa012405c4815887617ec30d864b115e1a7c9f58ed28c2f1d84786424987d24d9a026cf0d039e0924026875f1ec101367868617039e092402a875901fa3b4c02688c7086a560c45b87c7102a507c0378e5a84931d6429288b2809b3c340008643042e185c0e787591da6015407e8435009a16042bb856f0afa231c40a8ec70022092405748c78bee17e47b848b38c261dfc3be872910170bdc3acc1531d0d185e30983e70002190c78687810b020e1c2bb837b0ade0e040d186171bf238049b383231c221d6418485770c26068c1f3856f0f0216041c393670ee234ca30bcf591e1a202c79a8a790aee184c0d183e70ade1e042c0838726ce17dc30b8f631da61d6445c93ea90170fbc45686a71eb11d1e3328a0480ab0154786405f8c3e015c3a388ae80ab017c0ff81cf03a601540e7880b13521d6430d81cf27d61a7c45788b31555202e02a805f039e26a4463880b00ae239421e81511d4a1b3474d48c79016231c2fb8aab82a23a8a463c7590c36191c457869f118e4fac5578edc918f26a402b88c690171d6430d86a515563b647478edd0bee2abc32588af26ca018c4054aaf886a202e4058ecc95571a943ac861b00ae4df434f88af02a23a9475193cb086a3a64405c781101522b679a8f1f1eba18dc53c41cf8002381202ac05f03fe0e041bd83210002015470289a9039e18ec45641cf80ae0fa43c0877f034629e42f985f50c22073c0e98aaf15561d2a557cea91eee1d7c71e4aab80ae1dfc2bb857d0a9a1d0c3a68e3d1d3d074e0a88ea0839f3d5421d8f1e80ab017c0ff838106f6))))) (q (q (q (ReplayFast.packedGroup 6 0x20644628692814b11b41f383e9036a2d1c24e86cf0a12198c36486a508d600ac05281f709660f3429181c1085e181c9339269036608cc335880d035e20bc3c182a303a60f7428b41c187ce0fa40da8b47014a07dc259852308da12743678509079a00ac352924f0c0208cc0d9880d105e020415140a5836a00ac23683e707d22d1c24e86cf0a121b24052842f00b2476c92781c124a102961f483e7247e4784933926900ae08cc05285508a470b4423683e707d206d45a3849d0d9e142433186c90d4a0cb41e682d905ae148c21781d324ce49a43c1866b035d148e2ee85ef07ce494c895924f0e4e148c3918233298e22341d6897e8a1706d41f483e72d7a46fa284c1b507d20f9c8ff842f240d12ce0da83e907ce489c2179220838318041198dfd0aa106d60da878307d20f9c24e86a508da1774007801d1faa3f7425986cf0d923fb47e38fef0cd606bc7da81ed264a3efc3c781c1117a22540588f84835f17fc01c823328a606ba0dac46d08d610a40da84ea87bb2994148c79514d506d623b849d0d4a17741f4800f07d617bc1f383ed003a14247ea8fdd09661b247f68fef0c4619ac28582d105221c8428385a325ea126c17b80af1f6a08ac01c81b485230f9c7ea8fed0bfe11dc1ee82912d663fc452f88eb146e1a0c37792928a1717742f7872305225acc7f88a5f146e1be44e44509893a198c259c3e907ce599a255ca5b0f3229aa24ec46b085213c4236446b87ce0fa40e5846b08da111e1f583ed088d11b61f483e708da3f547ee842b1fc111b61f483e708da10cc21c923e88db0fa41f39245085e496a235c3e907ce23da224c2b72a45111e2e184198b8216121fac6a1286d0fce21d956087430ea40db952f25650e1e16183a9294d0da616095668343005c0078088833f067c0d087ce86cb0aa4974431387465b3a176c3e907ce13a4332845a8583027ca3e42918b4656fa12dc5ad145d09163fa88830a21074e2ee85ef0e460fa4913926b2d8a1d7452f41cf807652120e6d2190a6645aa0e0c69f259906fe02088a882cf14a4a49852a81f718040d740f98b42547a053c7370a9102363ad86b72721020e7248e43061e39a203ac0570c2d018e27a93272969016e330945a80a70674053404d8cd61a9c3434001809a0004214930101f5000602d804d03d207b40e7816700ea3c2479c81d3000218440e081bf1e820914148864d1162216407c86030a0e4e3c73f4001839a059c02681ed00b601d479c85fb03ce3bac0f48f09039e00b4046800104b606f416082ed1e7e506c45888b710b21f1c1f9808302a211dc02880531d32018c9c68e5485db1e043bf93711dd63c241b9837b07b60f3448042c19e7a1e042c0877f0ade38bc24d8033046a120479f898726e1096e000807500b63cf40b3804d03da3ce42fd81e71dd61e043bf81a3038e588402286391c5e00cc79f400183a601340f3805b00ea07b479c81e91e12059c0e78001070a0dcc91c8253048a1934458885901f2054428381531d324f4c73f41d380b601d402681e71dd607b479c87810d4a1ac49708f3e839b016c03a804d03ce3bac0f68f39039a1aec79e41cd80ea016c02681e71dd6073c0738e2f03da3ce40f48f0902ce00043bf877d039a074c91c82450c9a22c442c80f902a2141c74c872927a63d042868e7e848b1dfc3be874d0ebe589c7a041d380ea016c0e7804d03ce3bac0738e2f008a03849cf8e54839b01d402d81cf009a079c77580e71c5e01140708e5502ce07b479c85fb03d23c24016861103763d043a4875f08ee514432640758346013403a81bf0382184431f8167011a073c0f481e703da15bc2be81d31dea3b8c77f8ef9048a073414842458f021a9435386991df9074e0d1804d00ea06fc0e086110c7e059c04681cf03d21e0412d81d3048a0b020e9c04d03da07a40e781a300ea184404681c1037e096c0e98f0e85833c3414881511d4d0a463af864d1162216407c860302a2141c08f8e6c84b715bc2be81cd8a4e0732122c6a50d761ac434c8f6e839b3c349c7875882cf3c7c046c05b009a068c04640fb80b63cd2046c6131e6a01d63c0877f07d25a02031c38506f61d24140405b8002381402d804d03da3d5202dc04d03ce1e043bf861d086a016c1f3861314f24dc431e807500c626049e587791df1018e03a804d00b629e431e81e103be10d430e88af26ca11242988063029203f43ac40639d3e018c7b14075809a07a4786405b886a187402c804d03d2079c02d808d1dc63c147898075037a06dca30802d116222dc42c87c707e6020c23b80e701c2389c3a48e4c811b016c78f8f61101601d6308877f0efa589c394874d0a0e5b2c96b80f880b710d430e8059009a07a40f3805b1e0a2ba44579365089210542988f050f02054c0a88e7b1d2a225c03a80fd273205247a2836503be394435184ad1e51016e02681e9011a10d430e805903ce07b401680f907e6180c2848477282a22bc45b93650f8e112420a808300b603ec0b38ee31cee039c0708e27277a39320b3c04d03d2079c0f68ef302a2141c07381671bca379c9e98de282cf11a42d885910dda1dd442187b928524aaa07dc4350c3a01649b2841508d211242d885310b2217e41f0877501f6059c3af81511bda210c3dc8ef325561b7407380e108d21f943f1886d113a21e424285bf1b0e) (ReplayFast.packedGroup 6 0x5102007c00f2b8904de007813683c7003c0f142bf801e0afa45ac00f233d22ce0078ed6915b003c8cc48a3801e466a44bc00f26b5225600794ea8e37003c38d4891801e4dfa430c00f26e117ce00785f28047003c01146a787461a9a421d30d0bc211d241cd313000e5062417c06d287d202e1a3932a8f97010420247ad8efe15bc3be857d0e461c94307852885b700043d68eb11d820b6c73747ad9d160b6416e8e768dab000436a8eaf1c4608dc77c477580da4fe2378c26900ba3902327c56f0afa193a36ac0010de21b5475f46f1846608c471f46d5846a386a349cda7193e1a3c6e646838c5e1d0231fc5d70e81188e27c85268bbb04440b844ab873e028ca5e43f386fa0dbc17c42ed80164eb2019cd450f46367a00bc017006641fc23d9072806711fc2409244802f49cc845847d249d003e00b800f0331007639d87ca801f0bb4007801d002e292c25580332c0e4a941f942ed801e005c1768a4a87bb0efc311425b86864caa0d7c3c1054e4b42007c017003a0ad41d281af002e292c1ee801d056a005c00796a72d5a1eb41d2938705de558a00ec01d12ad008615b94b6803b005c525801d09720084b5386d504b624a42df889f0fbe536ca81875900b21dd43c6899084b7096c5254021802e292c2558a6b002e292c49483dd2b6a1774010800f0b1a255c4d194db013a0e7c3fd88e3056e0d54ab183a3038e046c4e7810f0c7d19de1cd957a8c470d0ca134509856e0d54a5843e9855652da1f3c3a72a4500ce532879f14b5007600e95b5006502ce15b86d880670f9c24b401d8a120f9c1f4845b0c460f9c1f4845d0852003c00e820b016600ca02dc2370462483a019c05b07ce4914939920b24ea41fc2ff80328c47005c3788a4a8c430e14417405b80b6005c52545eb856e06be1aa956283434a6cb47405b80b6286c49484d70342003c00e85eb10c206bc388932312ae02c44e78623147a027c08a90248bd755ac02d8a1b12520684007801d12ae02c404f85eb13460ad41d2825104a61b6c1bb88388bd70f9c0d0956b00b6286c26b907121061a0453594c70b4a28f41f88a0528c60adcab54447874618820d0c05b034221840d79323088d17962d68758888f12e41f941af93ea1e8c53241a18bd6179435181a12ad6531c2d283a72d5a06bc4de43f38daa286c4948a2f12ae28f4148c5ad101506be1aa834f2c61068602d85eb0bca0a4453286a3035e286c5179533074a06820d7c5e50bd655ac35186cd00b61a945148a15052229942ee8021001e0f9c00e9533074a0e8c05b899d12a2046c4e481c70146458c0878677203a40640d790208343255c22389a280b755ac2f585e500b61b2427286cd0d461a4c430829114ca177400783552a660e941d181a1038e086202dd56b0d060a4453288430cc6016c50281a107e5016e148805b14c921e605e828b21492186535879d13e9210e49484cb145d20f62d685be9073080c1ed482f8002093a416c1112ad120761cd8c88903300041c28373054e093a40ad2a703050fae15383ea9017027c02c47fd82a643e23f6c29b01e91f362c787588f970d34a67474787461d1a176c2ed0992138448643f387d20f9c1f99247085a10d47e943f387d20f9c91e83f324b91f1eabd811128d91f16b27889e8f5b0eb435093432c611eae1e593ec8ef316fc43d957a8eeb26d44bd8f3712691d7e3dd88a30b7d1d662df887b29d91d463fe85be8e930ef4b54474786a20f6a379c13327691bc63788a0909962422378c4d7097a2432377c10f02b11b562c7858b127d1b161de96108d5f4a642ea46a7a9fe0f6a350c3ad0f151a6e1d6888c8d274a9467946838b4e539a33fd5cb2922144a33ad68f02625682336c21d018620e2326c4bf295d192e2d294c68c7f407c80e901905b208cc3c346238042003c08d46218686411a300c3a30c01185e2d395568c270af4199872f137d180e2d285288c030b0c1a182fc8bdf0b0c1a185d1877e0c822c0c6610db5148e6c388770fe112ce05f80f0888f1a048b142ed9236132c511405982225ac200bc50905da24a4259850909c601642918017088e4b540b48a2f143625cc5378956888f1df422345238efa003c9c1844689670164236c5a10b8a16e4235cf230325095615392dc80b30164502825514d6199c236425592ae0f9c1f4850908b6170c12a877d088e0dc4446425587ce0fa4284845b09c6118400e8df1096617ac2f285230b02111c1b9838500021a6412a846b1ece3dbc71f86ad1356246a2c0c3e707d2142422d84e30966118400e8df10a46005c1b8838300063d5c23581fd04a9148e52a8a151246027c29184471eae1adc71b45239c7e1adc71c450b8b6e1522284c059140912ce1f483e709d2116a236c46d14c91276394877288db1e4c52d446b88d62844340899688d719e433d8986839b073490343ed8b6e152a1f5c3c126d10a8e2d0829d8b6e17120e9c2331c59072e299903683831a849ab405980b210a40d041b5885a47fa052c231211501661f383e9036a2d1c416846d0396179400b800f07d617bc1f6849d0d4a1b3c36486630a120294285820303da12cc1e681c1085e01648ed924f24a218ac13185510cd64ff440c80e701c220bc462907321a60a74310822b24aa4cf43a093810b7616120e0c6a507d24784933926900ae098c31285510cd6)) (q (ReplayFast.packedGroup 6 0x250c1ea8dd6928708344a189690746068c4d980eb239208c42ef800d003e17c4068811b125a1c8c4d189cf227926ce006801b015e422a4a1c00d002a0f544a18dd693570f545904969801a006c05783a30bbe17c482e83d523ea034439189a30eba48724a1c459011124de0068015003602bc001493387860e9c960492b86aa54422e8c4070a5111ae0d28015003e06a40a2937902910de614a829b13290cae006801f02350b6e05f951884cf05e40c9408388d6177c00681a7003e17c40d482670236020c394832b07b20f5c1e9837907120b6c4e5432b84ce062e1aa80d1834a003400a81a32b46375a041c01f001a099c08d819108d6069400a81a9065605144998083125625a4068896106961742068c10f066204cc1aa90f48107007c00a819106560514492808307b20f5c1e989ab03160de449b92c1021e3a1a041c015003606440688943065616744da8dab136e020c2bc89b30b8926de1d883d1031624dc4ed89d50b365aa2041c0150036034400f832b028a020a4dac00d002a022400d83a5015e5512041c00d002a02242f381a50be236ac960874b13ba04bc04149b38afe53645564943803e00540c8832b028a250a041c0831d2203846fb49ab834a06a42e849438bce06942f881a90cce0d5496c8dd707a60c843a54933803e00541958145003623f44af89bb026203444db80bf214d0cae2ce85b709f226ac2e289430a51099e4e5893304ce11ac006801f13e20e3419d81930656046c51c859d25421bb44a98a672b9227724d5c5b7002a007ca469417116d250e2f38015263924e637682e0926711ac53389530326099c4f885b9125f28e42ce89830b8a249451f85e7001a005400d8ef109d202c450b92f114560224500809f01023e02133c46b0bbe003400f85f10a0e1ca40908933032624bc49c83c704ce272c19d86fb1285099e0d281a9138e26d44a68397276a049c133493988d624cc0c9892f127226ac37d89ca935711ac4998193125e271c4da894d123e276c1cb957d07661fd43ef87eb1096248c1e789ff050e0a6c52889978cc613a436d4939939627744cb8952925f141c4d9893913de24bc2ca86fb0fea220ca5a89eb065627444e4898f857a3182195c1a503520f1c0a0873b0655260e3cd8a5692c716742e24943869a4492499c111022624ca487c90f128644c421c9126928710bc2199128921f3e647cb842b1f3511ae4e5800d003e046c23581792646250c4b1810f0efa069c0d48a09121e260c70a8193074e0e241df83d10316274a4c1c09d013e263c9528a0a92c705e43be81a7035204547418193074e0e241df83d1031627724a1c46b02f2007c006811b1396260c4a1811312c5260eb03819292c71df40d381a91d06064c1d38389077e0f440c5893688d7254c492801f001a046c4e58a0912c6260c235819113c6027c4d549e39396007c006811b1421260e4b181a314124a944c189e90b421df40d381a913c6064c19883a7298225824f1c00d002a16e40c885c509c6022419d810f13c602047bd4983813a0cec4ac819112f9258e50483970b42258c991810f203e027404f8a17254a25644c185b9130b138c2e24963a646258a4b5c4e90b89258e4b58a09072e1df40d381a90346285404e809f12c626145058169075a572c1c4824d0fbe06441d8828710960f3c4f34a15821e2824813496b94120e5c2d092a513f625ac2dc85c509c64c8c4c18a11821e409a4c1c09d1306263c04087c692d725644b5810f013a0a649dd901c9413003400d80af254a5702502cd27281d27ee2d08ef109ce527a4f4ce1505ae3862497c9392b9627a2133c34d0641062e4fa89cb12a6069c1bc81a9003e00344fa811b125e043c73b8389072e058415e8015140a27ec1d881a5220a39d41e4818b135a427413382610f9e2a92502ca05078627c2502c015003e27ee0a190f5025e25ba4e4c331066a26ca497c33113ea272a1bcc00d002a007c0b489f502360de40a1892f1392257c0978e9c9393007c00a816906f2050c78581a50346272416b8e8d060e3aaa4e4ce71060e39aa497c01f06f200344fa811b126e24bc4d8437986f205a40d28015003e06a44e449f5801a007c0d481a305f60be438b811c93cb0aa48da49e19332273e4bc86f7133524b64bc810f12592726190960d064526d64e3833b13dd26ae19d89e693530dac19049a3929602744cc499d857a4ae24cbc32f2c11264625f948a89b7137426d84c31601261e7c496892d0e3e34073900c9303028404f8b4492ff5b3454f8aa30cf22a9a4bdc97b1f5a45d40a990f692f725ec7cd8151223925ee0a7814d1f9525ce14095ad057d255e00880070161254644d9564826b04d4199872f07764a8a49fc5af0f991f8e3bb85930fc5148e2918e60896f16c4263840f096d24d623484c10fba21c43dd80f1090612c403d83ef158524a630492e6924702040ae491ba9ba03d2486c6f90a25242628081390a992406aa4800b26c123de2d785d491d7027462f94de916352d44588eba8a3f14ac28f852691cb554c85348c987561e4233fc595022a19fa463c1311d8522c64418800805700ac02b8dfd27a90c2e185830723ad0c268b9830922bd192610f92d106d6093a01ac0350c924fdc458811323612316039842091874d6428c8728917f03bc57c8174917b19843b548b78b6e) (q (ReplayFast.packedGroup 6 0x560678a46801b00345338015124a25340d6879914ad005615b8014929b00541ec83d7129a29843c982b714ad005600680cf002a291a185c30b13e1005600a89f092a716744b5494d93ea020a006c00d1249033e06789f0929703340658023026e580a4a3c663055a250e10b803f0421041e1648106853f03ec119829e926f18b460c468b8aea15cc9aa868b2b5d24ce32e95cc925f16e40c9492d89f253ca48fc2a92579124e2718492923b18243c441498016001c0a44917a23e05347e6405b80b641620f1c34703c517c626585f08eeb113c3ba45dd8b2a1772255c599095501362fb804c90230a34408429d8b3a0a72484c5bb121124561d2956c84b70efc12d46238b3a188a47fc60929591b561bb86d48c430dcc31048fb889e50ca459d1bb11650c5e1e2831683c70f140f148f58d7e486a16ac33905a922d619c94f890f30e749a346d5870a22d2348c3ad2cd102a63be95e0806300c405493628bcf0eb44f245df813e177a006c00d0bcd17c614580c12cd5003600686d50329179e0068198866f0adc0cc4321872e39820d2c2f106ad00360068f2313e103462d085c4801b0f2c43c94950756003419680d1034a064a068c33713b20cbc4e2400da9520344a4a83ab07161a44a548879001a0ab419083cf10961f7c4a9899f13960274aea4321876a26b20d2c36b10f2179c0d285f103520c8c19081410e8123c6282946e8d2321e434848edaa3a545a43cc7d301051b560b4877d12651a4652b87a114c1177e47b80bd254d05ce1c8859902e5068e0d481a307520be2186c3c718b500561858a670106177c4fa83a9133e177c00a85b7061a254a2efc30b0acb0d4c041446ba98a171219bc33d066e26c222cd59126d90de627a867e845f1a8c36840158616020c117832d13ea0ea41b58953034a005400f81a914ce267c19a89dd064205142dc830d9306198c6eb82ad135a2494a8286811de2285a117c30b0106254c2f381a5002a007c2f881a9045e1cb43a5834713ea0dac1d48321024e05145338a3f133e0de418685b114550de604e8924861b28fc2dc8e890fe22224955892e845f0c2c0418353003e0054185808306f205244a989f5075228fc1c881a50346299c4ee899f0eee166c1d9813322f6455c8b0830d045e0f3c1438002845f0584424884b107e1f7c117969288a304cc8bd4379834a0d1c23583268617299c3cb8a60861316bc9a9428985120f3a001c00312490c062d38788816f31bc3f44003816e0034001835301060662067c79d14cd003605b80cf061200344cf89dd071e0424196869110961f7c4a9801b813a05ba006c93706f21df418583ab258206a40d183010e3a0c240018193079223ec006801b015e254c51c899f013a54da1bcca67016e0cb4067830906f226644ec869110961f7c9b6894a86f31e5c184430b819e02dc0018356819f033c184c00313e1033e05b834501a2003400f801b133e272c0578953023602740674123899620f2068c295133d033e087901c816f000c4f880cf01a22c846eb8003034a048c19a834113fa19942288459123a293c05b837906120c2c8e84379a40a0c2e2668a2486134dec266920a82472c846eb8003001a00540448665016e47ca067cb21001a0054a0440b7816e0de447a8297122d02de47f89ed053225f2001c18b024602dc00183c1077e0f0c2f38015003e17c43a1899f135a033c0a181a5069e1594185830922cd0c2e187830b239d15968fc830b22e5048e00183bf13b9033e1458924816f000c1e180cf078225744ac80b712be0efc00f80150286048c14588f082470f0c1df8961066206941e891cf0bce375c8b391f7061e47e43b193e2819f000c1e0899f077e27741e18015003e050c09789ad002a006c0678879124902de05b8a670246000c1e083bf07621ddc2b281631396267c4ee89ad0732087415e87cf0ffe23dc492456580060f0c4b741238aca020c52340b78dda1594006801b00060dac3c885a7016e007cb03812307820efc1e183b1133e272c4ee896f135a285c4a98a39072a0af40b1821d28f6028c08a87f11c2e20fa2b2c56500062984376836b0f2216944e586f9147115965338a610dee272a001c99f0006003400d80af0da90cae1b983da800700340d380150352006c19583a70712000c3c780b686570cac0d3801503520f542b2432b922a23b448f899513360e8c195899901061e644c9432b8746177c2f8874d139e1c8c195491f9bae0e8c2ef85f10cc61c8c4cc89e106570e8c4bc832b125a0cfc89248ed91da24522b2c3890aca000a476c3a3128601ec47681a50352068c2b289a30106375c3318667135625a43b195dd1366251c4a6891f148a29444ff809d29be137414c957e928f0e8c006801f0cf627044a3811b021e0cc488f49b393b619ec4eb49ab8746268c6eb866313561e144a6809d123d26ae0d189ab2b5641043c282d9138d26ae3c286bf14a1268e2ef85f103461c8c4b489ab136608cc4d190429367068c4d195aa9357068c11b82352346268e3c2875d14b925a64b48237046a46ba4b4d04d0466417a4a1c9ab122b069c0d48937071123b67ab92c1128623b247ec437276d23b61d185df0be20f5447689150e4523b647688fd03460cac0878968922b247c6eb8663010624543cc891692d3448c8a782d92205250e7ab92c11356) (ReplayFast.packedGroup 6 0x16dc2cf8ef10b8a047425885012602150447991a526e63fcc7d78fbf1f3a0c3c0a789df06923f32479c3df23b649548c0830f13be0d2419344b187be23bc25891a511f601b49289313249a21063568a58896338147ea8e03289d04762db859f0b8a121c42088ef0962109c08e44b1890e16dc2cf88f311de4c040c883df0a9a096c03b92fb096123ce1ef811f096123be1ef83e11e6a3ccca27923e823b0f7c2a6854b0c764c340098007023a12c62588e8722563a0ca274841890e0f7c1f08841247e4c042a0853f23b6460492a830f13be0f7408f84b12255210628085b70b3e171424385cf0b960f84247945526e612c481390ff228244cc11b93010a8214fc88390f912be451a258c4b1010223bc0888910896324ec08889f8858355942cd8aea82b725f44a78599142502de49780b70582056c26284c71231056e16088f312320b04420815b0682110443587ef12461e843cb894914a6043c4b742c19082241c2dc890b0582121c50c8927010212c2485c59d09721712420c9070b720b04420859f1dda056c3d08944920f23644b840b79282056c4d58a1d12160d041c882c1140e02dc3cb8a26816f1e3495289b91316043c04e80b7124523ce3d0815a90cf16dc9e04841941a26ac49e47ed8e02069a0adc15b0fda0b042dc8ef114311fb60ad82c10fda241c4798ef10b6e248448947ed890e280c160848701021fb4263884112ca12c627384b08fdb0b0450389671de216dc4908a1e89630f7c1f089b682b7249c52c815b090e219c4cc415b890e219c0ad8a2d14c616e42438a0312aa277c1e384b11482050439d960f135628ea0adca2d090e280c19a83b30b7205a4243886705360b04040815b148228644aa859f07220f3c425884f0fbe1f74abe80f70fda28ec04e80bb018213e44d089af0792087c15292f904f64b1c96494f110c1056e04081330882056c3f7886a896316c4258486789be13344fb44b187ca0f841f1844110ce21dc44484b1282214da4ddc869111d26de7f0925b234a49124dac41f0842175c00384069367101c31149b180ee4c324ccc971145a21061db8840932718ec61042c1890e249c50182c112a9210605f884092df1e344e142c189a60b02220c3df07c202042204945928a25224b6c4030c1e1e224a2c9ab146524be2438a02924316cc4b793452d1d23660bc88d88fc712fc257456787220cec3f98f4c890f249c4aa87e3090e13a42718992890f159c4b88487124225144a74921890e1f8c1e58567124225b42d0892e9243121c2dc899901a224824ccc5b901a226624c9c993058228624ccc5b9090e17142cf859d1426266451a49ad8412081c232492f925e171233fc6f90cfd26ae1ef83e51347165408882452af9214e42987bf133f52cc1e749798fbe53ba243c92712aa25e44cf859b0fc60f7c1f283e31476286404f95170fee1fd40888871110614543c28486933f159c2cf8eb712e12676161953492f3249c4aa859d0b8a159c2dc8978933721c42434995848a3bea4c1d4912af525e61cf859b02c21ddc1f283e30b521f943f8868b2ace25924a2c5b901a121fe444887e8fc7159c4f9819112e1159e2b387e31e4627ca160c3df07c6545c2cc82c090830f841f185b5260e060a3f1ca2d076e249c2da88410ace0f841f180bf281e1ffc40187df0f761f8c2588a19099a2964778878f13f615d41d5942d013225544e69479147521061f083e30972260c5168927017e4c1ca0747e387c20f8c26084b08acf29a42b384b909c6260c420456794d2159c2cd89548acf266c53487e30b3a17145208a2d0b521ddc0b183e507c6159c40389791ebd1f8e3bb816307ca0f8c3f18a31128a164c77d87f10fca16d450f47e3947616cc0b183e507c61f8c4ca499b8b6e17142c3829d14d21ddc0b183e507c6260c3f287f114763bec4aa49998222161c1ef83e3013e55a43fb8871090613045134995911625ba4c9c993132a283c2668906932b130425f89189327281c51084d9121526162cf8984930716d45164841908225f62cd8597127921063bb816307ca0f8c2b388410ff61eec4be8a071216559c4a0497d87c20f8c2588979817e249a4b7c3e507c204c429b496b8b7652324b4c09d0cfa422a4b0c961018202f45f74961991e02fc5dc482f8c7620ba4afc30f005525366ad894d0f3a1e8c6f0494d9ab625346b3495d99461d024acc2bf031d25363ca8d648a431224290932892970aa40d3950c919b0acc0db953e91670e9422448ad9e9a55344ce48a38cc21394232489786620cd4664489580e64a3a02dd66500b5224e021959f0239208e1528eac84f309e404795068e37028410e828b104621e237fc59911b91a46145821d28164aec43c45f99afe1e646c245f38be6043c0898b7a8be72d440888cd08acb0b7446681b2861717e437f40038006252a0b2c00302c9003e001800e8493000c1244137800604da0f1c00303c50afe00182be8353000c45941a7800622b20d1c0031145062e00188968107000c44a406180061c6a011c0031125007e00185f2802b000c011400d80c24f7a001c00d0006069c00f81a90616005404185651e92068c959871729e9005600680030d220054185800d03150c2e006800306160e94b34430b801a000c348830a8e4f0eac39349258146534c79b4031811600c2067c5b71de1)))) (q (q (ReplayFast.packedGroup 6 0x5523dac8cd01ee35f403d84e90cc21192336c4b30a1e1ed44a78671193e139c58883b5051e25246d380c10f2e2ffc62c8dcf281e19b4401868d0fba24f46be89558cc21b424a7c7b50966143c3388c9f12922c441478da701821e5c6e78bff26a2200c3ee893d1afa0acc9a749498b723bc249ec0812a610f7e1ef84088f6b24f425940b7816e1ed23d9c0b70f651ebe05b87ae927b2e645888d952a2e027c3fb87dd193e0a3cac28da68dfb088409b46718966174e3cd8dcc8967143c6ac85d30dfa139c33884b3055e518a259c6fd0a1e19c42e984e703222c445cc891117fe31649b6809d0fee1f746be8da70102131c259493ba86a0512488c2af074a245410f86db0406093a338c5d30a1e1bf40c88b1117320e7c0b087770ce22ffc62c8c9f26da0ef405e821d05161fc441f9299057624441df834904d519c62738191074a0ad436b86db0c5a2ffc35186711276094c4bc87fe90830ad49a746fd8a1e2e6437e893d108125161a494b706da3bda49ecb1103222ffc6e68da7017e1334a80859b1d72316237ec50f1622064406a80d70d262ffc37e90e69277327c9a88da6924b04bc69245d39b2a174c2878b99124a0abc58895670fe21fdc438819117fe24f494c8dbb127524966ca8b112ace1fc494c8191124a2ffc4a28c58924b559c3fb8821124925164888941874a0ad4a5b493d9b4e502c62c493b9a4a56946d34925893e327a160c3a5058124466928c9f07764efa2e9c8410ba62e644888d951b9a2c44ab387f710e21fc494c809f0b3624945ff855f26a634941a58915016a25a462c4927850e52da2e9cb11173224446ca809f0ba62ffa492c6792ab5148e2da80bf0a4524862c986fb2be924460c8850e91cf0f240c7449f8516087443c4365879205a41d4821f055246ec1b2945f0c4202b40d3849f12e5233604095fa91970eec09788a382220602442c0812b3521066e687931b9d1bf605e80bf1919174e6e68d9509b2373464f8d950526165c33c85d28bcb116c31d94448ba702f407987d90fb64a6443794810ba914561fc88a28a1f372c6e885d31b9637442878514860f0a9c183450f8dfa37442f2850e8f9f4db4ab38c448bcb2c442f284cb1b4d17965cc831319e216342f28da68dfb37440ca86fd0f4f143c6e846fd8a2a1bf43afc3c311651bf65888c9f173231642f88da68cff0ac4ab84653856a1d1a300c2952c89174e3ce8d588b97374428ac7991b99143e3ca8dce895f0f74b46825a86231ffc40087cf10760c42220c663119a1dc221fc68112490f9633187d303ae0d341168d6c87c70f0c22443e1874611221efc00b0a090c1e1a895a685830ad46d5411d8c1e100a05bc0b7023a1a341f1830712aa163cb538a19088228b208ec11d0582298c4aa80b7060e0f8cb5385150b1e0f7c1f283e12d5a531c37685a5147612bc33f850f056a5a8c4e688850dae190c0308869097210fc3298a02823b0b0408e80b68a2b0f8c18396a72d5a531c376856d0b4a19cc11184af92aa02dc2c783df07ca286451d89a10a1e524479b43e394d20b042574307858202dc4f987a314c50b0649d835512760c1c05b8515147629a43cc8a5905820f0c1f189a1074a0ad41ed42c18eee255405b858f12e216bc16088410212043c4e684878e2e18021f1c927060e29a405b877712aa163c0b083e507c64db43f884870fc91456183895514d21d7c44387fb1df50c1e49d8955016e163c1d39607127a1fdc3fa8871110628ec2e583071432169caab8791139a1bb428a430792aa02dc26a8307124d172e49d9607127a28ec3fa88830f0624443a68955016e163c2e983df07ca172c3d388e71196248437e850e9243248451d493d9276581c51d89552b961c444e6475f92aa02dc088875e927724444f9492f85962692488c0b70f3a2442490c0b712aa572c08a87f511061d7a488c911264629a248cc99b0fed24464888a3a92271cdc399801e922326ac4aa490b844a04da160c95502c20f941f182c08cff25541f2867e920f0af4199962c8a2b25541ef83e5022a1452479c33b076e2812477c66708c1223e2dd8083031d21061f283e312e2277c0b1900126a51d7e1ef83e50b1214422e7c2b7088d12be05b879514c511062d684bd0881121e2d68a2c88830f841f1875f095d047652c879f14c502de52480b713e6047424383e507c22904501819112e2249c2d981310a6e223c4348441098e28b2258c2a7088d12ae087890e86d31bd4255430787be0f8c04f85990905057e04c952682b702f473e411d823a02dc4f9411d823a121c0ad892709a6280a0adc927023a3c8c23b815b14d225541ef83e306d1047650c85b70b3e17147788487023a13e447784b1260201ec183854d00ee511c9868b8710821224200815f0b0a00042e7484187be49344209250860f13e4477930109620f7c31d8c21261a004c00383071e3e14a478e85270236161438f86df08de007a183c4f911de123c24483ff1d8e0c1c47985850f020922479cf571cb23d4c06d86b712310c1e21393e902ca1d9c39d85851e16277c74e83071da1173e10a83d9042504762db859f0b8a3bc424383df0b9e172c1f0811d096223cc29f923f1fba123ca2a804120f2499c8df84090c1e182c0d8926b24ca4c5c3ad86b7194923ce08e848707be0f84479923f1fba0ba42a748f3890e) (ReplayFast.packedGroup 6 0x6e4aa34a4d836e0fcc9594a4789f21a745238088949736841908cfe8f5b1eb4a334a499d6a1e4234ec041007a14a2129c2530d39291e034806d291904062dd8100948b07942a541018272224408049d58ad615a44ea94710a9504060808a0b0a91041e09d8106948718c410b49e9842e27a41074a4196be337404f85dd16bd28fe10996c925fd27d610089f504a128be9d78957145d28f6247825094770954022c045049d28e61d283550562558a510c0bd1441223e4478a09817a2822447cbf501822efa00cc01900164b6c4474a37944e153251ad3ed0ea30e9450885bd0ea2558a519c45b0ee517e62de85f91b0128c67f0907f01ce482a517d59f028528b626584e11b6128a63b2878a88b7116c51484629457244c007876e94530104b484a15942a370a513d4470a9128960388067042d288ea878548944302fc6494a1f832a061cb0745d18e26174250ec95727f1286e03393c491ef0d54af4475186aa4fb22d7c5af0ea223da24ed375093928663cc8d34942f44448f9814f22d528563cc8dc894271e641498cb294230ac49f64a0fa26e3f840a69188941b4d64ae84a0b8afa31741c44a09817e3252503c4ff18ba4ad400f4a05818202f45f84a0387320e5c5ba4a01856651aa4ffcc830f2a3202453c2bd021e57aa148d65119ba3394677829116bd1de62c7877888830d4c22047bf822616fc16f87bf114d27ee4fd87a50f3a377a4fec5ad00b127ee6b087991acd27e66b0879f1ac9207e5bb8d672cb23a220e1c1a703850aa622d804108c5070e154821f0752093c0e1881f0da527de9d780b893eb00ec9c349c195fa12f4583471f8e3e27024f9c4f90a9201dc9e049f1851e32524f7c1111b2527b62c6858f16e9270e39b89c293d7515412849e98c1a19a226dc4cb09b613846b849e78e521daa4f2cd43013e2dca022c0452709274e56489d293c70e4c1c88ba893a7274c585482582d620924c7c32f131d26e64dc80ab0029278670e8a7d021e2b12264c9e1099212f457b49e19602135457942538446094a4edc66f2991225e4ee889713b6340a4d0c9a117ed277e14d828f1951277644b8341067632fa4edc33f196927664ec8cc91ac61bec6a849d99aa6332c37a8cc4933b0d1c4ce49d78b5a2c1a4eac56b25dd274e58d86fb158d2746339801e912f0ce444b49b993720052126c21f054a09324e7c4e10996135c6c442e780020b9a4e6c4dd099635ca4e5c4cb09ae362a4acc3c912b1272627f854c938f0cd419d8cc0938b178c2eb8728938713e4007891313830ffcb5c49b991221f5a4dbc4dd0996135c6b449afa60251a496841e1883a078432049ab80321404a3749a580da46b24d0c6fb0dea2f124cdc99b16361e7c58b499b8f321e5458a499998061e64604498b963a1e5458f497d980e1e54604497991220e224b8cb1f0f322c624b7cae10f3a2c7a4b4c0730029259e08a8967056a06a41d394b70b7a25940d48115298e16941d38b992aea373c6dc8d25120e33c24b3c8f312cb344c08a81a907860f924a7c1db04250f461e8834f28cd25260098007024123ce6e7879f1b99180683f920b01ba436a1f2c2b107cd04560c981a90332168408a83e509ce3ada1f2c1930352066408a8b1111e652a44a494a90c020a1c25985a11a8230cc5b78d470736166479b87f70fea21c4419940704661e2444686ed0756331c08782e3067e0cc46ab83e51a0123ce0cc85b9162206a408a94a9016a253c0d485a10b8a2c440d494a909d236542598b992a2e1fdc3ee88f2929f12cc6a08c3316de351c4a78f3709821fdc3ee88cd1a7213a4156905892bf4214838850d2049253e3008d4118662dbc63e8d470b32325a4a4c29518b123ce6ca88cd1af922163b28640822b04546e646898676043c344433d867a3b94b1687df06c22a922b3c09d2a4904566ac895f162206a40cc88f31ab24c8c4af829b0fa64a944a7811f1b722e642ca8c59013a25943fb87dd1b4e33c426681150676159c44289491afa0d34271911c92cb0274772816f021e339a479cdcd11e635644afc7a11b9d23ce6e681a9033235645888d950fa6253c14d895f06c60d845cc8cf12a2e043c19d87f70fea208441988f32c0a3164376949a92bf0a6c5cc895f19e10c661d6831892bf16642b3494b8d425854380894a903f07b413f42d3903e0e341da821d05a657da4a7c391071a2d5a49ec11302b123ce050867d04791f3e34793a28dcb1b9408185048ce31a3c4c8466d878a52ea31ec63d0e9518063008c0f051e30ca2efc39702e9174e26b85de8a1f255c9c04247839e4e12121c243048e0e22259c4b30142027c59d44b3988a02745c142278f3206b20f1c1b70d4d06a66e884b30726143c588866d03521f3c3cb895f0ba619c462c8bff1b9e0a546d3894f017e23cc401929919e21f74424893d079e35f4196833510ba349477881e30aea1a54113867292bf16e477885d28f9f06a45888d9518b2369ca0588750ff61f3c5cc41a98cda12cc28781a90f2e174c6e784e7055230424a7cbff281e369a4a4c3b31a491ed63bf932c835312cc1e581a9032519c61db8bfe835319b42598b110a1e05a42dc83c90ce20aa43cb8d951b4e2e646e785972a2e027c23484c10fee1fd43ee88710fd6120c1f787b5079a198c36986db0d2a13a40d48d7d19e2020408780f12822)) (q (ReplayFast.packedGroup 6 0x284455c87f70fba20842b088dd0516127c46692d91b0923761a585bd152654d41b685ea8ac30d2c5548bb3194654d405d836d01e60a1c6d542398032262c984897d09ae0a2c10e88dd14d2028426b839b1e6e1fdc3ee8821119a03dc11c825f00f606ac2b082b7069e56f246ecca3017623745344ac182f2065255cce891e6e31b2557cba30f3e2e9a555cd2f0f3e34ca552ccfb0f3e33f2551cd9b0f3236821cecf370146317a11fc39d0d021ddc79b80a30fe21fdcaac883f104208fa54fc5ad0f9929e653c8c650f3e31a253cc7990f2a318a056c0ad15463772535ccfd0f2a33fa534cba70f2a2ea2533c1791a25299637696ac94c31cec1a592a892eb02844ba4a458f2a36da51ac6790cfa2ec22a4ca450a9128a65c793511659287e19f86ee8993135c2644a1385162eca508c981150a028c55449b785160a4c63348a7950a2aa440e8b188923223c248473d875a28a2267c9b7099d1bfe14a86fe8c7318e439e426d856609b2179c397114d0b9e17982e692cb00644b2449387f2124a505c3ad123d259e00c8966925f1cd44974a0788964692411c21f104524a63b189289187183c46140358bf600d247ec5fb11f925ce1e4897291d70e6c4754a038b1e16fa4e0c9cb138128063ce8db693fb043c0c04061875601843c849b999fe267469a49898b7e5374488c0a1051656123e1c11119891eb6633867918d91cf639e8c7f0532302a39ec293051630d2239c4732cf518e614d8989052a304a0a5cb431406052a2f3c041042506be10891c3042d00662f392a527da06bc00c95011315179e9f681af00320a9c1d283c107b618e439e8a3b07d607a42f3898a8e7b06bca8093ec8c734fb40d7950100320e22310cdf32d41124655f8a9301862c1a0d7cd1300324fb424881af0ebe192c4c541af835e4fb42de95768b4718c42a441af8b7a065400c85bd27da12441d285a313164a9453286a128ae188426784eb035d18863518a008b474fb43af84908adf3c9c94044db8082102a248c01927da16f415884911baa4b6cabb8a390236035c26d864b1335136e2de899b13c22c6495284ef099244ec35a910e892316f49f682b12aee0064248864b12e1124606b85bd023e27844b892a509de1324887913b213e1ad41328ab887132c643cf8b1c835f047c0d742cd8e7a576a0ecd31b049d06be4f09136803306bc9f68019122a0a9c10f83a50b7a0b3412a8ca703b218840ca8911057e16ec245849110490b369f6801914760e9448a83eb03d256020d7c38927da006448a82a7043e28d41d285bd296e329c1a787c303b206541d2821f0782282c2dd8187057e0b342a692c3194206ba0ecc3a5054e087c653885507824d2c1f581d90c7207a41668a69003d0e269f6801914760e94153891526960fac31c81e914d21a6212fd4cb1b0504fe86180e31f8d04063478ddc815b1e7c3ca8dde803304049f682b1015a09b42de819502024fb495280ad0b7a0e94aba83c300320ac409f8dd5023656c4a5b8a35154a2a7a09fc5bb031e04fc7ad89b8815b344c9f683a5056252dc0808a350b7a05a42dd83c307b655d41c480ad0c421b4c36b865b0caa080c50392af04a102b69f685bd146a04041c483a52aea0ac4a5b92a509e2136c12f80ad102615ba056c101146a4a949f682b1074a52dc2de9575071213c426d825f0b4613e41e180190b76063c09f89b9015a1a744c3425faca6158493a920b04be1eb21c4c3a52aea0f0c00c8169056252dc53595f3059e18847ad92b507121a8c11086370106153a4fac34f2d6e4aca1fdc08707f6117a3d6ca67142632a2111cd9f1bc2559c5d341018b7a0654080822314021eb24e7cdb5174e27f46e347ad8b7a284411184eb0dad04069f683c3003216f42778a350446273c1d28a1107b655d40808dd5262a4e1408d8a7913ea1eb4908820d0d5a48323d6c9cf14f23f148b4814d221d15be4b58993143d04069f685bd074a55d450894b7078600642778a350446273c2dd8a61031e04fc5558aaf09f259e4043889102361eb428f852d0ade112c0804aaf953e1e7c6da939519612aae9f683c30b76063c09f85bd09de273c5088aab011200ec3004aab8b7a284427789cf2cf129e64e789f50f3e29e24facba31b3627d467d4aa58f3e2a8e3cc8de0953f2e8c6ee8dc31a5e241c67d4a79852632c2537ca05192202fc5dd4a3f98061e7c603422384464fb406a82b1074a0f0ca5b881307b605a496d8a35147e57ccb1192b52a961a8a51fc3a5056252dc53547f98cb6007a3accda10f2a367a2b0ca3f0f2a33fc69a8ba919661d64a7682bd077205841cb85610ff128fe6f08ba7196205843bb8cfd1a662e9ca7682bd07320ee43fc49f5813e043c8124979a25205348bf422392f218b450886a304464fb41d2824f0b7a080cab1497994224fb41d294b714224fb41d285bd2ac627d49f685bd074a2844ab18a612be606541d285bb078600640c79623027e28fc00081b912f129ae9618635278d29a6111824e94cf1e543cf8caa94cb22343c585a529c10b6616c96c294c706bc71495e294770a9c10f83a5147507661f581d9137129866f98aac94bf364c6778321172d297637c8bf894b716b402cc58f00b1180e27c860294b3432c06e906494af176c9654a55aa1e5ae2529d0cb23e203847e54a51a41a3f8c07090dc949f) (q (ReplayFast.packedGroup 6 0x172c2d58ba30ea2162c2df889f12e21f7c79b823e8ea30b543a880ac903f043c44d47a789ae25c237ecba30f322ea234dcdb10f3236da267c3a30bd511e61cf8681043a0e721adc13302622f2a16ac2d506b6344c9f68479078620f223cc3c3003206a41f08a110b56162c23c8ba9150a2d1426b85bf113e21bca058b8e88f316ac1aa858b11d61f7c44f85bf09ae133c58f8aa90cc21a04ac5955886b7006416a84790d3616ac4c4801908f216f41d3835b0b561bf42c587a7150a2d7c26b85bf113e22044e7864b172d1e9e2d5858b11d61f7c44f89c10b7d1bf62c58c6b174e2c7479b84d72d5d1a6e2c58d5917322c44264864b1b7111e698487a70b56162c5348f370fbe227c49885be85cf0dbc1ed42d585aa0b9c35086ed0e220c6423c8964897b1becafc42e780320b5425e94e316ee207c4b787df09ae227c50141c5875205a41e383470586528c6d482fb256a0714173818b0df912f62de83a50bd50b564b382d50d36169435086ed13362ddc6aa8111097a4f6a4cdc5bd05aa1a6c2d286a10dda55dc23cc58b08f2135c5658b0f0ef30de454244798b5616fc44f87df1336297c3bc8a4085ab162c00c85bd129a0ad40d4898b0b56135c2df889d113e20dc3ef8a69044611e422382d4959f04446774ac98e2e1dca498c4d7131518e631c8930958f0d14aaf4ac3853230da55cc343234129e61ac8e60949704cc0988a88927b04cc49e435f82c213d4abd85dd02220d7a4e7c6f92bf1266e56594ed1509251e5d38f4d19f924fe0db824c8dfb1bf48ae490b869a0ab40eb894700063ab44858b3c907b0e9c224435b856e55ca16ace612ace0d641ad82d51a6911e6ab38a4a86bf14441af84788ef3044c9ed44ef826604c45ea42918b5616b46d342838766344211cc3b717d500669f68291003208e41418d9b0f3256346d0429180320a0c6cf879f1b3500664e08239050600641898cdd055e2e2ca7687f5106624fc5f58ab91a222b3c1794019850600646268d9f0f2a36843258b8b1b260e6c3bc85ad1b150a0e4e093ed04720a0cac6829087c7162c561429185060a442de82391a2613bc4b88019047e02841e480b5210619f434082ab003a0d543a38d2d20ca0cc467c4283852200641f188a7155e2844a6385a505050f8e53c899b014216f4277858b016a420c1f1867d0d023cdc6d787df1079237e2a3876a8abf0ab4a86429185224fb21cacc3b0f3a31b2148c0191a2608e415783c9158e28442af864b074e0f6c1f383a70b16273c1418b8f150a2e5c2d685bf113e20c4a5b834f16ce0e5414842838b163cdc14187df1b4a20f644f883c8abf00645088ac90abe2e3c5d4846911be2b3e376866306aa1dca2afc58b0abd2b262c58a690abf3cdc3fb87df10e2227c2df858b0abe16b424286811b6d2b1e6898239055e00642c58aa9189e2d1450885ad00b2315c3258c6d26125a2c55c83130fee1fd46168c2310e220cca03878505e524f6198893c803b050400e4ac5967e4c4402c8c50872b0ce41ca82bd0226510a561ca11168a0a0c62b4ab9869636ac1b6953495570e8c1a795b68e2b2ddc3ce8ba88d2f0ab434b8714847f16f411f4a3f975e1a0460049fd94da028c54349f994ea028459944bd897a35324e5c9f90f461e946ee49b79e36084a4c4c58b13961e344c489b71e6e30ecabe8c569397162c4c488eb136f1f7c44f85bf097a36d43d18d4c93132ddc3d18ba691d73d3479b8c2291bb04bc1dd89fc806b41e4813904920a64224839862b085a00d211cc23919164fb446e88eb2c0e162c11c8c9d157e13245a6497d874e0082493ccb30f3232b2475c23919662d3411c8019182e1a048b18c9491bb08e4645858b04724fb43488abf169a0e9c264934319391c6e658879f19591a466588795196508e611c858b0ba7163c5c544c989ae027c141c11100b217742ae87f511060a0a1f1c67d174108e600c83e3189a2bf411c93ed13962e2ca6d87f50fbe220c44f94c72d5a16fc2d286ed0aba364c4f7851287c74fb411c83e309921a4400c85d32c0e1c6c46e881d1e6e0e6c6e187f50ef20444441855d05070a0cb56471bac0e00642648c57168a284438d80588ba726dc4538aaf0ba628fc1e1881d073659ac6ee80bb298e328cac485a51556049c6e188cd86724ed2453cc670f3e31aa348c3e30032229a1f1d3ed0472233434883e311bb2e3c26b85ad13111a461f185f1298e5ab42d286ed09ae3cdc3ef889f0b7e15743fa88830d223692466c9c127da08e41f18a851e6e1fd43ef8883113e16fc2ae94c72d5a16943768b0f0d23044485c43e3874e006455484d70d2231ac2d783e317651a4600c8aa909ae0e9c2d78bb307862d145088691119a30b446e828707b60d3c61189072686315a46ed585189d233665180bb124e03ca348c7db0fbe1774a6385a518ad08e611c8b8b04722bf400c8561989a17c46c54239803216f411c8971136e08fc2b08ba9044e2e8a2b0c21d103a23ac24fc6811bbd08fe636822718cd08e611c823f150a2ea43488b8e847f00645a24239a7da299c11c89c10ac200645088ab90fee2084466823f0be2127c6db423f873608740b08b1f15262b4c34083c307720e7411f82870e8e2b2a466c0191382284455c87df113e280c38dc5ad189d158600c856117522d145428b2d19d21c6a2b0c73b0032) (ReplayFast.packedGroup 6 0x135e5088afc89530fbc87e4365808e5422183c7ad189905ee0bd84a90a6d0bd64ba8b271759095e17a8256832f027c26b405980b20b4443d85bd1556065a02cc2d110f60164183836500650c1e02c894d05a221ec01983070b4d016601980590f1a2534168887b0c2e0c4c4b783950daa16b426587150f9e280a30bc94d0c2e0b4443d82ab0b4d185e4a682d110f60f243a385a680b300cc2de8199129a185c168887b062601642d6869a8dab28046a64059929a185c37e8a1512e208fc04e8a2d00b11a5e0d382810d2e1b52585c1db0cae085a580c43324c92bde3a5876a95e73fcc7d785331fb904feb20813f2cf12bbe13f827b0c5a1b52575d643245506f60de953c929b00cc168887b0b7a54b4555894c8d774624299925a85df0bbc10946b1aa861aec35586b124f91aee94286bb24fd291692a8533230127fe9d981d48faf08943eb411989f204623a5c5db0bae1d2a3fec7fd1f5d22765228db48f2b37243ca8dc690f7057c68947a3a85e007a3cecbf50d1e300a2a4d2ed0a911c6e1a38dd28ca7030c05e8b048623017caaf430998e2194c38d815f06221e745df83a300422afc2c68c7906124a6444e8aea86230c44329479d9052249a38dc15f1cf1194e32980332d4e1a42329c0332a5a27fc3d1879c82bf057c638865302be00cc38d8617124d1f3e43d94de8ca7057c3e78c7100665a9c34896a70ca62bbc55e8b4b182a163ca6f87df113e048c6494aef8ca616345a68abf182e537c3ef889f15d7048c64a47cf82be1eac642428d851a1f3a374c5e319e90b3e37482ce958b027c04e8c1a844f338c2078cd682bf089c0af87ab14d62ba4666475f8dea2d52113c15f0b7a1d7c5628227254a00ca113c97119f6089c67f475f8f56057c666875f15892ba6b538032958b057c6728acb184617c45af435f86be55ea2d3c9fb0b4e2b12573c72f15a5057e0af8ae7074600cc3c783c30b7a2a145d48a69044e1d1c15b8ba292372e3c26580c11236048a573c7ab02be2dda2f5c72f1a2d133e3478d4c87c31cbc69a415f8f5617ac019815f2a5a16f44b7898b099e25c20afd52d099617c42d68ae715d2280c44f87df07c2359c61d815f1d112ba62de894d2aee4c22573c5bd13f655dc11f45eb8f5617ac01943e187860f82572c4dd0b7d17aea9685bd0d3635346db83a30f2a17ac6da4ad58102137407b46538786194a3d2c7a519f52b16aab89fa8f3b1e746574aaf98b21cbc6164aa39b2a1cbc6884a5f8b5a2e3a080c1011b6929066db868f1bbd28ee11087d694171e8c67e49ef8f3a33fa414d5570b4e00ca188c0330c2e32ca12ec163025e0c440be826104ba20a20d0c3b7034106161de8184939f0db48e249c1ad2e3f824d4c04b080d266ea729690931301dc0a24965a82608524a3d2372286054c7f7493f81fa4dca498c635003d23f60a493a8919b001c08d46d78b4a1e2436b87190e0e069a377c79f2619155e1b689a8873b0e6c1ce4159821e05642ab86ee8fcf13e428f45578aae1f9a44dc89b003d156e09788cc85a71f7cb49816f0ab60b4a402c80527450b7e0b0838f021e0b7a479c46910310b7e2cc80a32d261fd44199291065e0af416f95df1e0523ae2da8671818619c2453c39f0df6572c96292fc903316c4a684317856a188410f83a5257a143c40c831691370f140eb834d0316576a437c59d0a5520f62749462903f5864a1847c5a6761b6a1e8c21f056a0e943be94c714161a844de85711476571c18b83d08c9b166433e80a31e6e51cc32647c191261a9a1d6c3ad0c121e423d3c65703ea4cda3cfc637260209fa3acc3a9127d1d4619886ef903e3d32264c4c91e99155e2ab87c08acb18142b245d3826604c45e645cf807223f22b0c2d516a6044c5c042d5821e044466d403385aa00cc6cd85610f4a35122b0c2d5006600646ca85611a222a8c6cd879f1b3e581c6c983a7026616ac2de8b8b0b16337457e84e100b20274aba8c4c8b170e5c19893b48ac30b540198aa31b361e7c6cf96071b2600646ca85ab0b7a2e2c4f7819515fa138402c87cd27b6027466e86ed038a313226ac109090d00ce16a85d309aa0f2c16a80190f3a00cc6ca8b8b1b4215843888cdc8ac30ceca76810f0fea1f7c33a87eb1106212c5f583e3026634442b08c4d0512242c64545618d424c8c37695f91b25135626a8d1305aa162c2b08d4486bf0d7c3f8456185aa173c5c583c30ca60c4c57e85611915173e16a80190eb22e2c3c68d9f13de173c3a28d1102661cbc8ca91470b97052405c458b89aa0b545c585ab19ba27043e644d795a2027461344d585aa00646ca44c9821e0cfc44d43e586760e341e742d58f560b52144c38f076a0a221f1c33b0ddd0e2619a86f285ab0b549f6435f91124aaa16ac01905aa172c2c5835f0712581c26484d507ca28442d585bf07c6227c33e87df10de3d9479b8b8e8993581c1f28ba30b56162c58c84d70b7e1f1456243e58b162e6458884c91b710e262c588f3114e2abc2d58f370fbe227c2df84d707110d7e16a85cb1a260f0c2c589670b560d7c26a879f0b7e227c3ef83e50b1616f4abb894686bf0f0c1f289670b56162c1c484d70b7e227444f87df11022abc7a6835f154a1e346e145cb85aa162c00c85bd015a172c2d587a70b7e227c3ef87510f321bf479b8a3918d91d4616a87a70032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0c6ae46d5891e5192355c9c10d5649c421c924c8d5710f4b36469b81c642fa348c0191afd19c652980e501da3e2a329c019162518ce35195868bf3268460245a78b4e33fa2f8c75b250516fe6f085bd9aca1e6c6ee45bb8f2e1e4c6b045af9ace1e846ef45ad85360a5463145a78f2e33f22d2c01919ed145e00c85168b1f363433d8679188516363cb8dc68b131e6c601452185661b4a0d6c019035a2ada275c019035913966d88b0709be35ca270c73b2a29132e9858c208987027c6cf43d1852a319a1cac2ab06922cf21c5d3511b6d0c265a28811171d0abe4088b0680b32a4402c8bbc85232884329415f8d560b6a091c12316120a54628412385360a5c55040c38df2347a02cc0c1017a2fca019ca7b018629c200cc01900b2048c2de83d113f600cc38887a48067006402c81230b4e00ca02cc05909860a4400c8123072a0c24157815f1296138404e9323071633bc2658a5a855f299c15742918612048c2de8b3110520a42270c0191845130e00c8b5e872b282c66643098246006402c89ee82470164261839502460abc00c83a72a66057a091c39509860e9ca9983950986581c14880190612048c2708cef0b1216ba091c123003233ea261c12300322a921cac12300321e62091cae900b200645358a67055e0f0c09188b31845048e00c838b05222d7c2c794df0fbe227c091438b80323392157c01917910a4600c8aca84bf0cec42940198b7a00640cc423f8c660c9a056c10f02262e5a00ccae9003225c401980ad0b7a1bf42c794ed0fea1fec41988e314ce26640b48355147208fc12f89272a660dcc1578b17052206a42dd801d10320af419882f316b21bb41c58299046628544908dde87174c843b7846f13850abe00c8a2d12e10a4605680190dfa25c4a7687f70fba16f451c823f013a2b542fc866704be249c155835501ee01ec10c963711f224aa12fc01912e21bf42de80ad147208fc2f8869a815b006457480ac803300649f641a3ac8e30c2092c2ad0b4a1b5c3c484eb0e321c1c33281a280332ba400c86d5003225bc26585ad0f9a1c5200cc12504be16f415783950cc60654485838b003206a414884c309721b6a261d653098616fc44f88a10fbe1faca76893d16cd130e58b8b9680334d3c00c438b84be0abc1ca95330b7a065448584c3071604944e6858d09ca06ac3388b6714be0af419885208ce327343e686710b5a02046b944e5824a0e5412f953306de0abc2de819506aa242c26189cd0b1a044c168866309ca006423b811f07160f043528509042201ecabc808926020094020867116ce0cc488d9121223218742168b348ce31f343e385ad0662345a2c6cda5153e2e5a272c49d0e961dc2261ca8513ae00cc3e6934f09850e5609287950b12262c53495cb0fbe227c34841258f5604944b383950b1a25ba1cac9670b7a28e4338898a824b04944b7871513da0e54a6f87df113e1392092c25f113a0494534489d84be2274092c3550cc6049244ec89d29da1f7c44f898b0b1e048a092c77326ea1c4c0d381248d23048c44e467194d22c5c265889c8b5735ac6b9940b1b09163638a8b1709961b52272c1230da9097e9f6825f0065137651d8b9884bf13945a68d132d4e13740d484e512ce0f0c12f8671056e0d54224836d2a6a2d9c1988b45051647ca272cd132d4e13740d489670786097c33894ed0fea1fac27282b706aa11249a7836d190e54d463c810f0b191396a7687f50fd61fdc3ee83c3056e0d54224934f06da54d408784e5185a31042c6c33112451396145809d15aa1a4226ec4dd169a097c2de8a3904be137433896a717522d1414582b709ca4d3c5bf44e58b1a020448d44dd89ba163c12f867129da1f7c44f85ab190e19842728ae5856e1b6a26ec25f0ce22b941608841162a342c26e8b1695cf5a0c9fc4ae58b1e53b43ef889f0b560adc348934f18811a462f8934f1ae516ae2d58ae484bf5a9c3388a690d22097c4b393090be2227212fd6a7162e12e426e825f056e518a338c671006529865738b1c8ce319c42de96a7033119c64b789d713162a14a7687f510661f3425c84c30cc219c40d48a6115a60bcc376877307b21b6a338c98b13ae1f3426184b9006625bc2988b1515a60d2c59b8b0f0ce22c7a59bc66107f2179495444c389862bc2599c2b72a19194e3298abc964f04c48524b21817e05fe0798fa702fd177e62485de963701a40a24b178b561f32481c197120528668f391db08763efa40cca191a5d05ee1cf87770262058427a81112af606043f89299111220640bd8f5e8f3333ec3cc8cfe962b163c3a846718df60de2192c36d06490616338930503091f0e54087c2953335943978d0493df27bc6664a81821e044c5b6475182661d422d3c5a7199928ee5d3872f16cd280eae58d928ba315ec2b685d12ce5272e64283b91a09169e2d389ca8f7f0f14a6646eb8b2a55ba121c001048512f62c984bc87a3272c37542cfad4e0f42082c105059d02ae0558a3a8a4316243df448d891a148219ec391067928062b6888c935705ac4d5405b80b647224fcc36f28fd1e763ce8bbe920727e45b040a5814a58ec11a8902814b4734052921492eb476c92682eb2301143692791410a1a4a1a4a6c6fb0df2367243dcd8b017e2bf23e7c67b1b411eb60518a988c2f2d045404537aa1e4bd2261c4c3160d) (ReplayFast.packedGroup 6 0x161c35086ed0b4a02a66cc82f2804b0df400c83a7056a558c19694c70b0e192c35086ed2d4e18841678ac10ca60f2c16584e10a0616bc1b985bf07860c8404f810f072e46743fb87f505761f74438883301520b8c11081ab04a202c406480252b0a501c07d85c7108a203a00cc18d06fa5a9c05a8653074e006427085030372065c1908599021e0e5c3fb87f50fba21c441980c9280e24440d685bf2d5a558c09286ed065a047c17182332039006632996a700320afc0d383210fea20cc53282f2803316941cd96a700320af4198810f02de1fd44198a6505c1086e1dd8163107e086c66f42d382c20e3404e82d286fb13ac58c427786fa09da241c4690982120a3cfc79f28712666b26899913423f72512c6b5232d252e0988133179d18fe4a585d31a19176e6048793180d041e5d286f9172903fe2ed863e81431bdc37c8dc08033028400c80a301fd0286050809d020d0e0e115838309ad269e1158a25134e02745bc4a5b8efa169a4d9ca3913651896312942094872c6451fcae10f362c7a4fdc9fb1639068e4c081a3013a2da23e1c7c315022d3a51cc62300965aaa490ccfb021e248251ac6b70d5a3fe2516d07924ce120491f49d793ae44ca512c981134d275e4eb913e913f227c4508d3a85f30d3c17c4a21905234f250ac29b14170a3c65649fb96321e8457049ef9f461ab47cf41b5a42606d490349ed8d6a1b0c8a449dba7f247024ebc42d22551fe632a87f8939b461c91381511fb9186630c861d0c3e478a4e1c1bd253d27064f089b7930215821c3c345070d26862188fea933310f4580498b948232ca4b8c9371b35133e2678d6092df47848f7853322c90eb62d083ac92cf04c46ac495ba44648b423e906a9297174c0978be4927b183ca4c493799161a3c6c544cf899e3212493c52d0ee6051c790852a92470cfcb17487f90fe4aaa344c3910d11248667d81131721246e1a98ac8824313e4280812091931684464490f8e2e5aaa463c3530ee122ce0fc8aee91631a3c68b48a395323562450c7a11b05227e3d08d3c913b1e4c6db436982220da244dc7a1196121ce27180d08ceb0cec089867490a70ef4463482398ce2016635879318d91ff61cd94b904791f3e07b8af902dd1ef626c9612835b0aac0d685838b060aac7918cb28daf220437545f986c61ef22c1c58305620aac60b45838322160c1558287157e124464a8b4d099a4ab22c1c2ab056e32b22b8c3bd017a20149eb45538aa643ec8bc81531f65154e2a99123029a3f3a2a9c151029e3e82295c7fd22ed127e36b85f88707284404e8b8a860f0c1c1c1867d0f9d0e0e24f8d9a849f28d45d6867b17d1065651f8be682db05b40b582ab1c260054038807300ce093c70196a1155a0f041c1827d1eae0dc42b88169155654cca6381950a5625fc41e85530cb61b24203895b1c4a2b8a2a9c83d04261b6c98d80292cee269a295d6a10b0615c46f7849b126e26da127c3c107060aac0b6816b1c260054038827d00ce01cc03783710af215fc0b4968312ae093c42a81b702360654791882306920d5410187b50a56154c96492c28a5706a43da92c90e4614aa383c13102662f4a295cf570f6a15e42b8857f02d21714b1a852b1bea138c35f967719aa2f7c3838b7c90470dc497b47b589ce1b6a3d4c4eb0ca5177e04f859909b2177a362c2930d891d0630586da8d2b107c03c8a4288af115c02084088c6b16cc09888a28033006457a45c780321ea22dfc01918ed16be00c8b648a07006465e44e18032343a1b9c0191a310b2e00c8bd0857f006460f41b9803230a20d3c019188d063600c8b9c820f00645c240ff803229fa064c0191a29006e1cd801a808b0d4c91c400383ae57641528045059606e495e8003074a0dccb50821f2566208c4ed81a701960afc09b89cf020e047c07f818d019206620d3c045054a069c95e400386da0a9441181d7069a199c512894300050b2e15280452bb2023c28184e12bae4af41b6862d0cd2208caf7806f069a000e00182ca8a070a940228251263606ecaec92bd09c20e9410f92b310460f1428195790111140e0eb8217069a064c0cc80cb057e04dc4e7939d020e047c07f96be89c3011415281b983720942083c63522b2041c3a042cb83ae4e6c1e284e12661092e4298b76834f0e940c9408f878a0a9402296a1043e5764aca81a70f6a0e94411808f0196064a047c2a5008a09440dc95d92b2a069c165882303ae092c101808f2735092e152804504a206e41e296a1043e5764aca81a70f6a0e94765877f10461b6c4ed8193057e140c0cc85b90b8d023e09b92b6808b023c0eb804504960a94411961b041e0e941a685a78b7e12ae2dd85ae811f011412582a503ae208cb0d82130cb6576434a83c51d96011412583a9074a208c04782a503ae226c9c28df1008e010c10986c90cca51a42d38b77199a12ac69e45a78b4e214e5d48797174d169e2d3810f121e20a66c187971b0901161528823043e01120acc33f02b1206692d8fbb23111fce2a5943d0a9906162da81848f9b53c434c47ab8e0a4e623d2c8c711621d4cb1747998b32027c45f477f8efe1e0400f479587221fccabe471986d646ca38ac06d08491c1e6ba96331a111bf620f94870c621dc237ac0191bb11b5e36b8bc10dea2f1a36bc6f714b915be2b786ed10e63c9c94145ad8b5a)) (q (ReplayFast.packedGroup 6 0xf2c0b983e3144236142cd879b1b023bc46b98d6b2a2e027c3fb87f510e220cca03878503863364179808f1a1624b46bc41c3a3760b1c0e1408f9b0a263c04743e3a9521a42047c08f1a150f0e1e1874f0be10f0e940875525150d961b2874f0eb645321b2d14b0eaa4542190c01913cd0b3e3b78a0d0ee10a267918d3c82e705cc5bf41c59de235aa0b9c1731afa1a440e28d850b421f4c66c8397264635e42ca957b06f21d443fa87df0dda342c3f5884b01f2526c3c88d3d18820db419d83e30512049caf78c86838b35f40e28d3d059e0c8466c433782225664abd43218d2206445f1832115e10b3e34895cf0fe24a640c88be3066e2bc20e2c59b073e1e0c0b98d7d0d222bc43cd8d81038a3364087833b2b9e1fc43fb87f5253221c441988832d1e12f45f185b91de235cc6b585ab013e120c6cb87851e760b8a0e2c79b1b020e7c1678d792af61fc43fa929911065a3c3758be30dda1e141c48d0b038a3104a82890b190d0b3e2cd877702c21a442ce82cf1ae616e42d88ef11ad6559c04f84690fe21fdc3f2887109e612a4241417386ca34f44148d7d1b062dfc1b28d3d07860e4420c817302de35ac9528af1013a310220cc41919b20f0c34885a106821fd43ef883310962bc423583612c0a1bb43c4446b8d223ba4a548c4088330f0c34885a107220eac3c687911af21bb42ca954f2af50f0e08781111af21e3466c436596fe35f46c1869106ca33640878397067e0dcc5f181312c5e287c4a883610fd23614418837d927203e21b9c1910d210d96348836506e306445f1436595e22dfc1908d7c866f334c6b94321826216cc3488aab190e4f5c3ff87df0642361407c878d0dda1b5c6bc43219556321c1de834f26da060462081090562078a167cbe3059e0e441db86910032361417a8d6b0b3e3bc42ba8d732a261ffc3ef8e8901321262167c391076e1a441678d8109ce35ac17ad5211ae50b3e1db829b034235cca92879b013a36149528c40857f3ba46204221880610241b28ef083c315ac85941dd8b6e11aa0daca7313022d4a0cccac5152d034e20f85e30bc20662027c5a11ada2234380836f13a100d617a89fd151900663c186a501a6006479187830d4a034c00c8d6d006a198c0da804f03de1b4a027c7830d4a034c00c80350fa61c3c08f87650e021c3433194a9036a078400f86d10da611cc27384e9040e07ec05a840303ba013c0c98813010608847dd96770be507863c186a501a600640da80350eca16843e9870f023e1c04386866329521df42f08641032605a42dc8ef10b8a02d427484030332078415f8089001211d42c28541059e409c26b8903228e43e4187910685ab26045c0809d18850b3e05a89e10be615844c09091206e414c839830f07e2348215fc7830d4a00642d085b90bc21df4a5480b502d2190408f81dd102615042c284750012535c11089e10be602047da8fd51fd63e147f78fed09020132110c2cf016a08820eec11f03ba0afc167d13f1f3a10ec89542bf816a27840408a191fe63e147d7830f1205077605a811f0be60c820ccc4210022004c4784035a646066401a81b50abd06663c186a501a63c8c00c40358cc607740cc87830d4a034c00c81930fa616e427484e7295216840da877126ea1dcc39b870d003e100c44686d306de19cc2bd8549006a08540e380071baa4c3416a4035823e02d4a388a1b03fa00d44eb822181b24084816902920363ffc84585ff0de100d608f80b5006907760cc87830d4a034c00c81930b4216e427481dd143622341b58901031d07760cc87830d4a034c00c87d3023e139ca5484e9036a198c3b893750e96521c31e84032cee077429588bb05a906663c186a501a611b400c40d381a652a4160819881a706d406996a7057e1b44273819881a70884069888d0b420cda069c0d3059e0ad4386836d06d60d3400f818b2a71034e0da80d30b422ccc0cc40d3a98e06640da888d06de19cc2ba836b06da531c23985d90cc61b4411093230e221a942748403055a0d34a6a873b2d8202d408f8193293a034c0c781e505aa07f41b8803593c226dc01a4371816a275c190c0d9204d0b5608f80b5128e59dc2f980d920363ffc4559022859f1c04497856b0f110886b05822103310afe3288659036a0c043c7870106de1e8a110c1b50da635b43b4876329a906d63c186a5044200640da86cb057d06d611081b5066e1b6a165c99b288908860da846c83bb342c0998114836b1e0c35281dd0032139ca5484e9005203642d0888d06d64c8c15a870d08063c8c11087110d921b340da944928d22e1c2db8077031e064a0dac1b5023e275c4f0898105aa2cba0eec2b50e1a4c8c38886c90d9a1df4b0582cb0b42139ca5484e9111a00a4201837101b20b3c1a68771045a1cec0c581dd0cde59dc044800b297e1062167d44928d2328c0c940d9934e0362165c6cd057f582c0cc42b5ad5a35b40cc42218e1a1fb20d0c1a10f3636120d0c4eb05361a941e588a10fa633641c6833b0342045427682a283735154b1f41b1852a02740c68688834f101c4828404832f16d46b9418d8766342a026c1b1046e2034460804c804722a430780230a3211bc203412591720baa064c3c90d2d02c61d18ab880e701cc69b40a199f602846ed86fb1b7d00660cc86f50032009628b865280330064012818d298e) (q (ReplayFast.packedGroup 6 0x565237ad69b1395018623580608dcb150c37244578c16115a1dcc8c9004909761dc825c85bf0ecc16f433d852a0cf2378cd9f0f2e368236bccb10f2e32ca365cdb50f2e36da355caed2d4a119234dc60b13511a5e00988cc8d2b0bb49d44529822a581c0d442918b3a16dc43384f92d5618ec294930d000e008a02cc29100b11a462da88dc8cef4f0427c8a268ce3043c09784c90aaa1f4232cc88d0e4e1e22328c115298e06a2320c7331391188632086210c97463429992828c834994310c6c3039912662cf825102ee1262301c16b0b3e16142dc932e8be7019cb0d84e327f1161e2c38b188be317c42f986a921da3fd406d90928be73fdc87780db212917c651a86ad0d6e43c406d90968bc30d346e945c781fa199c2e38355292e2b2470445c78b8e178423082f509c6395a2f0c0fd084e01dc3b8834b0322050a2e3c77306960d442dfc11f11fa16743f340818102008225bc4b7004116be2459320832b093c0ca45ab8ce2294c34d8fc2836b58dc0da80ed01ce41fa1c1c383189906d6b2f8a30833306640da45a59f263e6c0728f868b0f2c1c3478abe8b070104236457f88423eec29ec013000e14ae08d84b18a7a12c4295457b91363212270c4e116ed157e0888d508abb0404658453d922e14aa29dc79d02621a4a232c6ab08ca008228bcaed0d29140e3d0896717b11346268802089c304446aa44d78f422e9a258c14f02a23e72254c47f2a1511ce0568b5e82e3166448c817088db24f4203446b8b420092000c001263651542449320881f103c3618a24881f45c4356916c84ef103c0104225878a09f413f822527ea09da231c28b2aa1117e13d841986de56da1f8c10f022230721f1ca6116210ed67a6810f28d90e7658f8b1d0f2e2b821bec4e70f510dce52c80e501d6401a1b8c33128e90cce0c887a885eb118c4cc802085e71d0420442e180ee34da169c95b20c611ec83242cd88be5a6401042c7acee008215fc3f100410a3e29e855d0a75025634781ac811f02544b44021811e008469e41978282328c4b589932c1d06362db84f9053a3c5c3014173a5c6047a06cc4e72799008634881910d223c8c0104055821e248a010c0550042336202acb7f00aa573c6c24021804201545bf80d915e235e408886772ad231049528d6a81b300845bf80551b0a3bec6bc4021874603641618343088e008438b81358ee607fc17d40219b0603643c683a30042063206ccb7f00aa036408495650f1a361206cc0d902e503e63a28339069e45ea06cc6912d561c7438b8d830b3a13e429496ab0b6e03e49f1863b01b2523207cc59d09f214a42db886701b34ebc0d38ef10319015634883710d22015407c86ed0fea220c3f8929916fe04d43c68d7902221654289855d26a6342c2238af10baa160a02ac1971b060634147837300aa1fdc43887f125321a440b98be319b20a742738af101b235cc2d58d0b26a231042588c86851f35e46c281971b062dfc1cf837300aa06345f18cd90ab60e8c0108d0a851b58f41e14197832e14c40b94197832e0dc434841978fe24a640d4828d032e342a146c34b0e761dc409a8447051307cc12d413599b201560b9869100aa342c3f892990322065c5f140d9ab4a35ca02ac6910b6e0154168813506961cec3b787710c1203642cf828f0af615fc27c8f232bc903661a583bf05a22dfc087828906961cec3b881f3296e0e9406c80b5051a047c813428da60222da144c73b0ee21dbc30482cd051213b414e4289811e0a2439441359b061a440c88be31ae601545bf83970fea20cc3f892990d2236045788793021e0cfca078d8506c20df202acb7f072e1fd4419869100aa04d414681730b6e064427c8ef1021e0a3c6c186f7067e2bc46b582e106c20bd45f1428f86961cec51b8770851b05cc02a828d06961ceca6a428d85a2047c2f981350f06360c39286f7228904d602a897d1b09015614680550032361202ac28d1a160af45bf839705a21fd441986911b060ccc48380550be60df46bb40559b060a34685869105a21fd441987eb0fe220dc5bf859d026a043c17988b50dda03e46bd85b70c4613e4b558a391366182c28f854b023617641e18055135504d6b5384e703220a745f081351af50a361468d0b0d221fc494c8191051e35a45ed95a515c50a3e0678172851b2dfc68587f510660bcc3c286910fee21c43f8929903220a340cbc19726a50a365bf8a8b17ba071604f8d968387571c695418d831a36020d0c38121b506363c98d84811f0634352808f0d220f2c9698173190e2bc42db83b5113e1e6c6c280d10fa633646b984ed01824a94620828d104e0b4c5bf418d9b021a440b985b71de235ac578808f190e0a3c5bf9517013e1fdc3ee95851ae5023e46c8b7f031a36140b98be3011e2bc43cb8d8303420cd400e8d0a83434db43ef884b0fee208414a869102e616dc11582bf0f360d8c6c08879038906363488be3011e2bc42d08b7f0342360400c8d83031a4b8c66c41b19e060d8c1ce418d813a0a540b9838f0d22043c344833d02de06346bc87f719460a743ee8e808343023c3488be315e22dfc0b988a10fa6336400e81b0811f023c5f18af11882070c6c0879b03424a946c241c39ae61a440b985b707963104a548a211de235ac57880bf2a2616d440187bb1b0e1a342af408f95e231045bf86910b72) (ReplayFast.packedGroup 6 0x4392001c075005650741068f8f0aa201d4015941d11a61834304802d09d6439487490b701f61afc3c28233101a230400185c88aa3182c927807511a600aca0e860b041a3f5415080e121a50a8632d88d304c31afc58c402b8f520984106860b1faa48fc3058261249e197432d86090c1618344698261054218ac6b685f52372494cb5a86bf0466376c015874f060a295c92a42a183ee476a14fc6b52cb9098632f8261085e234c30691bf041a0a7c0e9880d118208cc30482a124d509861068fdd03ee08342a882611f7d154640488d3041a18342a881d31fd915461068fb484c3197c32d86090c1a0834469826100ca1a7c313855104b24e5c7db88d3041a196c9cb8ff90466074c40688c10543235435f82a084c301941308ffb007203ec404869f0c4e154412c93971ff9235623b865b00ea197c276413f92f23f4a03ac60d13be083430588cd2392234c0fb82090cbe3f844ad91e524e603ec404869f11aa49d4a34813f0d7e01d24add2451fc210bc92d491193ce4922469c209041a182c32f83ad288e58d4104820d0cbe182c1d686090bae4c343d496a50c461c1211bc2371efd0eb64889206875335b42d34159920e2152001c47703ee082410689df0c1a196c32f865d09da47244ad822b2bae38b4404869f075a482c4698159272e215400183a507520d5a469c5d7261a511c00888d3141d05660ac8fdb1f7a4b347f34159885e056446a91de92b7183423b84ed057e182c30485d713d635b4240847709da25fc4fe80b512b528667e2842f240927f6610930d2b72261a4f5d20f1fca279cb528c21261a188c86f95b901c2016c55049e7a4be10bc7f2495b9f0610bc83b429f92b63fb2130d1c7085e3ee203ac93b1fc24794119829f00ea098493a946921b5277e304865f0cba1ea46b689df09be131458284c509be1e4c58149df8cb6197c58c89d9898e13924ebc43d139527464d4851b0bae0fc4008930c939744fc0a6918c9393462c21c918282b310bc21c926080ab04c42d98055021e0cfc50f815906c21fa43a795ec935726ac7f649b7884e504c19149ab8866499a2c4c5891811269e21791849343301c4cdc7a117b1266637683b8908b21149318fe9085e492a083c10716b925f693e9267086a3fb24b5cfed12d3493c21d927c92cf3fb4927895b885e499a4a8c439249d24f62f185d70cb123368e4969f00723f4a422c845248610cc7ec4845887221123f6c7c3023e2764892454b866a1e52254c7ed1b990b4e4ad84a905a511ae19a834118550ffe7e8922f086648a21f8c5d907fe11d21c7c391071e2d121eecb95021e0a26676811116b904ee1f88b44804b00942b4856b03260504651854b0a9a1cfc6104025804a16742cf83432cc60f7409d84470b860a2423281fd1c1202c2144c3bf004a15ac14488cd2602202a144c34307460b0cb3082b7259e0a221eec343074600942ce846b05860f7449e94fd0e0a50042f7844703e6170c232493d8ad215aca52455f8abe2dca49dd1ff241610e47e3480b8e76202a498c5ef281a096a1a3c3470e2e579a146d303051a4c32497c277051d12162cc8f3728e61212491c2a70782087c1d28a629233122428d4917874a36aa488cfc7085e47fa485d21323fe10b4903490786d64fea482d0ef0d824382478c4a3094a433a46ec2b3016921460608850844b0d240eb822489d313a43d448d9878a087cabc48cd8b6e5a72464c2771fb922ee45a80e50d771aec93c48b5a1d6429c29990d885af0b5c89e48ab8e8259f2450d41d0d9209fa44fc77325421a6c311482b879a20aa44dd0d321b210b48714879a1a610ec21790e326064362431d08920e610b483c464983ee080c32448459fbe10ac7f4483f808e123c9c24837a50610b492a482993be32041498d5c811f167427c948d011e16123f6c7ed1a5d209e2db9320901f07841f6452f83220352187c00d061e14ba25fc4c1097e2c623f6c72f1bb91f9e8bb92270a6648ea3e9c4c716311f4627482a286d30da455e47bd8322194a1b4cab514e22aec558836915291e8e2588e5708c91abe176968312751556099894b01822ed2077c0bd01de22fc3ec85550d5d11e657e8aa9150a2afc23c8b1e88830d541a48d3086270c4c1608440882f18dcb4241d1a4e20bd4361920b03e2479492d92710c3a0bd43528065153a09640e8869f115e1b0c90581fd239217f4aa0875524f2035c12c80650c3a074440d869f10c622bc20b95410a621d348a9479189c64d52242c0a30d0212120d0c1a123111e0e36f89308ea30e4414d87bc8e97027c05f84c101e21f643ed92990fbe1cce53c940e8e4f01040b384048e3b49ac93b842b24a5059e2ce8166852316dc148948c8b23291491f4443972e16445c54429860e0e0c82e44178852105a20ac429082900862218020888b1114010407f80fe008221dc43b0041134e2698020898f131c01044c5898a008225dc4bb0041137e26f8020887310e40104437886e008203ec07d004110d621a8020886710cc010443188620082217c42f004110b62168020885710ac010441388260082208c411004110f621e80208c8b1914010470f8b6a2c8212fc38d04bd192e3259264870728441c1457b8e9a15ea092c61f0249032615680c88ae30a2c2b842f987460be22ded46513d516ee2dd85bc8c4b0174312470d8566)))) (q (q (ReplayFast.packedGroup 6 0x2bf40328a91151e2a2423484bb058212145434065856e05f460840538f7a2a4c329805300ca2bf42cc83bb02fa0a740f08b112d522b2c2ce82b706a21c5c08696572ce1014e32980652c0e167458c87bd0e9a2bf408583a306a21c5c3b9876f1526014c311829d08a6227a029c72d15fa2c440298b1e82172a4c329859d060a16641dd812f15965aa405488ad16221bb439692a10b7e219a032cb0f0ca6064403240b79596229c58f4065822201941a883a30a0e0c143298afd155602dc1898449016a0dd408681b9057e042c508902082171c14085410d856e265a085c663056e50040d7850925fe23e43b640b780ca2aac55f83510a0e2bf458c80b7056206dc3e08250816f2074554409b857e44aa032cacb152604bc2c54053873e1ddc09982d102c20eec2d9936f0c6a06043ff880310020424086810b0fbe236c0cf886910761ee474492fd01361bb417e82bb137e0c540a98539051e13dc03280530c5602dc0c28865119e105418588d109a21112111c705280107de3c98b1882fb0adc56084e7023605f405d8a0903ee088c18b838300510c5ea3f827f06de07d44de42239582139c0fb80b5023605f405d82b72a8907de56084e7023605f450480bb09d219244ab8a1d0cb505f62748ac109ce046c0408179097205f411180f10fb24a6412e81f707160c5c48a438b856e2b04273811b09d2020425c822301e21f6494c825d03ee05f4014822484bb0eec9d0422382fa2b0427380990c920e0a0bec2b702fa106469484e9023602040bc84b9044603c43ec87db25321f7c12e8e89071632ca12eca291699088e560817d0832139c4a0838282fb13a456084e70236020425c83bb025e05f43ff880310021f7c3ee87eb01ea03c42d585cd0706088c189862917522d345af877704b918a604f8da12b9e33722e6d4a90032185a12ec39904b910662748ac109ce046c04081f796ce34443a58d168237173456084e702f218a405a865f158218a42e68029056e08943358ac10c52139c05a85cd00520adc0bc8419023607dc13f411bac324cbc409811b204e1a160a6903683ef0adca3f836f137a07dc3694419878217343148ac100520adc0bc84e90d0a207c94e947f03ea1062342cac10c52139c05a85cd1f0919ae560862909ce173455580b502f2197e06a900f02f21242314c629036e0d3c33f465b874a0adc274821f28fe1bbc0ec86c9058d173615b80990b9a0e944fa86288c930e9448f4629958252a44a08b0715962a1458f869115a518263d68a748b9b2b0427383828437086c3f845c995f62a0c0518aa684bb0af4198825c854301a415045ab825e58a22a8c6c924b108d611a8f7c897b16d4097955d26a5110e10f89af04f50de615286488197032ca47425f813a08acae9415d88860de45d4953b06f2044c19d84bd0f36221c5d187ef04be0574143899701022a1228ec79b1a69110e3d485b902261de41bc833b0a0e147414d825f110e52d4297815d010221cc221452f871a1fa43f58831109a267a28ec0191745143603c893089e31474a2c43ff8cf22c621d4d05723e2037c85f430f8912012c28d965a828b255cae38144854316740448a47029109e613c82a124de10ac93d42a1886e10b492f4279a4ae4904218924883a7493c93e842d24cd072626f84d31b3504064e980bd093d01c633c8d8e800718344ef80712392000c30586090cb6197c32e85f50f5235b408081f303f24c040e4884512222034460878503a61afc1198b191bb61a14632875d0cd6575c2d5827907fd074e50c91fc820301c400189df0c1a182432d865f0cba175c6b681012632169c0e989e9035a02047f28fe91fce1e1452041d38b4e082cab8882315ce016a0e4d1c9119a2114a1b921f244a10bc7e5407180e20404329415986d6520a080c65b163219740808793163904063048d6d163d01c6001860b0c12196c32f865d020201c40ac81c901023efa0e4c4f103e64c040e483ad1ada038418782a11fda5acc3ae86bf1bb507267c790d3085e43620acc609020207e48f68003020207e48ec875d0cba197c32d8609020213c46b6820b03f201c40e491d502b242f20e4c7851bb61afc8e940718cb6197c27884ed0b3e182c304865d1ada01c403381d280e3197c0e485d7184204040388fbf085e4782038c65b0cbe13c43048d6d0c1613b42cf865d00e2074e0e981910b4d072632f81010c16476c0fc80811fa904060e4865b0cbe13c4001865d263204041d4852f05560f0475943a98cbe197432d84f10c120ea2080c65d0cbe196c98c84f10c1235b40e480030bae14344f485a7035a0aac27881911ada15445378de1020243c43c290f28aa313c40c8888f2c49143627886091ada183410585a72ae2208c57380a489d70bb49b0430f9f9a488421792268543494c935842f1fe1074e9c0930f093505660ac8a6f032220a20acc2870006196c32e8159120e56dc2d6402b920e56da001c60900064a1c2a885f50cbe1834106802b000623542eb930d1fda00b40e983f710be1edc8e68e4b03664504168869683a7197c304802b0006175c986860b0a0e1c1428640758c520c3a001c20d0c1a01d47da88d30d7e000c2a881f7041a18242fa81d304662024406869f118223542e486870b9a1dec3c28fc080eb000c46980e10541000e03a802b11a6196c0018261283a) (ReplayFast.packedGroup 6 0x26d44629449231e123c8729285211609a404580c488fb190c4b440df940e01b404493f9007e254c21180de833b409c0758afd08fe11f489740dfa20244e4851912d2052037c0ce49538846444a218c953086210dc8934953a26a10ac89648a7a21610ac88646cb8d96353241bc83724d921ce1aa877090c33ad43b547018e020ad23eac87324191ebe4538b6283ab13e4b37419d8c0e08c4430412ba1a6436421590da825341fc839842b20f103160628129025627fa062c19d0f661ebc40d87d503aa04bc062491fa2563f540a6918092231c1450748e391c612c2487c58d1b91238e382930c91c30eb4a239634919b2334a2386b51fde464446dc14d228523564a386b52c6d1e1e3c386bf0d6a4a12469c5d70cba0dca468c21304320d348d34443a602110a132cf8f04ca3fba467c77d0a321e22466c6b51069230633c8d44916f12b46474835a4d220d492848ad8a162232453c133025e2ca23a0c741080d227e3cd8db6910f47f4900843123f52196432913890eb3eb47d484371f6121ce902842d23f921be9098fc7086a481a436c6390572242a414c829244d13de27b921290cf461c8c0842d23192196898842d2251218623e8030909b41cc21b9088837b02940de431d81022aa201ec4bb10620c7441d8115007a211604480690e6900f60f08831107a1db4106877907da139c422803c837b0944626403d807a162c10291c9041a156c2858193125205040de82d7196e0cd4661484589ce0fb4418803d107a162c3b68205239208343bc856b0ab6142c0c98929028206f416b8cb9066a3312300c405053a26d2202d33b08061f2c20285d71c8e0bd22b5c2bf248912ee26384bb15f90c7641d846d0b161804418876d041a08141058779239220f42ad856b0a1627542738a1d00d209cc494808905fe0b5c005831d07b60e940cc907e907b162c41e46018b16180417a87cb107b16245234601853a4cea236c1a90a160e9c199860108da29242c182ed141d18061998b1110621db450e881f0416180241dc27724b520c64ad88311faa10ac7ee4835885e3fba418c95b086610e491f4829a46610b49104827ad8e06ca16cc96116310b5e16c82d6824b1d842ff81248fa31f446cd481d8176125c00b8afd0c02039406f905a901f15b42ad465f8d6e2c62049c0af016a024c32f47d18fa23682406d133225610b489f43d187a21e8414c8c3a87a30f44405cc35013a2dc23fdc58b0ab51f9e3f3842d244e1fbe8c3814f22651f9e91987d9a31a053c89f41258d6e04923e9d0890ec2419a3e8c79b1a8900ce0198a6c8f8313346cd47bd898a1f4a399c1c510da21d494c87fb0e651ea62c587a88b47162c1b980f90b451ed627c86908f5b085410c82ad25d91ea6284855a8f230b5430b86f903311e1e90b86a924291de6913922b085648823b6c76d248a48fc218924c8edb1db492d842d24e11db6215843724c9043608687a88e9f4b943d442a185421ea23a4d6bb0f511cd640787a881b303643d447278fa21ea21f6c3ed0f511c6e3c887a882cf059c3d446f18e4e1ea2348cd070f511a1e41387a8811f023c3d445c78b8e1ea2148c2910f51160e2c187a888db11b43d446038c061ea224cc4990f5117ce2f987a88cd7243c3d440cf819e1ea2334c8350f51197e66787a88cb721bc3d4418d831a1ea2329c9850f5107860f087a8844308843d441a7834e1ea2324c9b30f5107760ee87a8809f013c3d4463592c61ea2151c2a30f5118ae43987a88c531ed43d440d181a21ea2311c83d0f51173643387a88927124c3d445c592a61ea22e1c8b70f51170631187a8805300a43d445bfad561ea22dcd3cd0f5105de0bb87a88b6f3bc43d445ab9e461ea22d0d4a90f51167e9c487a88b3b4bac3d4458b8b6e1ea22c4c59d0f5116062dc87a889c7138c3d4455b8b8a1ea229cc5c30f51146e2e087a88a1716843d445098b3e1ea227bd1ff08763f1a14ec29d0f51139e28587a889ab416c5738fc689a3028c53b428184f60a04963886088c31df41ce4449a6264ffa20cc7a90b6e4e9c9808a22882b020452143f1885a461a1dec8970fcd0ea62c48bd88477072411d8afc87171184163437f80724ac21b9c0030cd1086e1cf877706620af410d95ce86971cd4aed434784ee461a18ad28f000e46da189c37307510c2e274858085fb10ac7d542fb8bb6300a160c2c101c2038c88742c1a13e03b484d42bb81023af2121d57f1d1108fe27a89a2847713440e48b1883231bc46a2418581f208fc33441358f62101c1f8851a81f3000c96740b78ca6064405b80f9073e2a4c569855b161d03e6329805315fa16643de8a9302fa0a74588814702621324588813115a62b2c1f180f8816f014c58e406586960e8c38b82c3026a111a029c053069602dcb03806516322bf42cc8b1f073e19e40c28b112bce0d1c3768acb037323843c3418595fa019458c80b72c0e194c0298b1f0cf20644549834b0b3216cc0988185122a2afc1de8749030213545654185816a0e0c84540b78ca62bf40328b19030a3c8c05b8b0e830b019458c8afd07460d4438880531b56061458f419f874636ac1df880b03e61c6a0c2c3bf074619e41cf8287058616645878efb0ff6238c3c386ed29460bec0d5837f048608ec554405380a62b4a085c5b32555019632982b7132e194c0c8801900a6)) (q (ReplayFast.packedGroup 6 0xb9408f41cb8b02064a0d1d091039641e2025c04b055a0c2a025c661003213a402588bd039e183c0d183fd053a231c21341a389d2073c02588bd0c1e0b4c0ee81a285a703546ea82d287fb05240a382d38b3e16042ad41a380321984274804b039e22f430781a329ca0ff42f188c70e51068e274804b117a073c307859f0ab6160400c81a90cc2068c1698353083a1454213c7292be61b4220ece57141e109c20e84c10ba5109e7d780e3214d0b4e45e860f09d2078400c844b0082139c2cf81a90ab616040a380d51176081c0e6422fa0e6422482990372122181c00641cf8cc213a40d189ad0db5012e0d1866109d21b6c4d682d30e6e1984274804b0bb208ba025c2d3019e13a414e86610db6136c20582f5039e012c21382b30706196a169d3c909d22552074cf8701d23ffa0d1c66109d21dc40d187fb27921b420d1c66109d2142436d88dd0cc21dc427485890a1228cc21386db10ba1e8c0fe844b25da0acc1c1907f056e1a940d182d3070641a4827904320c6187c2e741a38346422c33d907321120494829467ba06a40e4819847b0c3e173c81841a383460cd4481465ba04e1a147c246498d163b946d243eb84a20faa30dc041292513460d18afd09a22a6a219d07f20f210cc7c24605909a41fa238c4710d0517b62c587f28acb1ed43a482730715154e15f8b0e83cb198c3b8842707164c6c10a8219055a07922a8c8f90f5914ce260839c8a0b0df401a802889fb12fc6d884fd097f12fc3e08afc89fb2c1c26c8d8a88ff366c57e84cd1b1511f6071833688e313ec36f865a801b186c323936b001910f62c0818e88732484144879b0f85091627a81110bba16541224431841607e440f827e88571c1c691812f17f910760988bf4880712ec6c584d3160d0b5e16b923087c304c41d4416782ce45fc4d38fac82cf059c219843922f90b1608f937307460b121eec0ad159e11ca18ec921051219ec09d428985120b4408983dc84933fac3b08fcc8047162c3b887730e6e1cec75a860f0efe12c49d78022822f119427187b5022e1a5c124430f857218e427b42498f6a0e2c986863b0b9a4ea402485c10dd216ac9808193032e0d5c10a41178b821c2c27c858921fa045c38f81190b16138c1be8a470b460e2c98082fd061e16143c0877f14b60ccc124841d12624bec2e6430f9c063d4c21d8f1c85fb11bc238801f083a0052019c05300650bc63478b4c859302041ce429f856e18a214bc43110c909a64c481470592530a113c875139210ec21e917e82cf0bf47d440c585ba089a016c42b086e4822013c3e11bc1002e3e18921052e04ea004c0270012002c2199272804f00b400489ab24bd002e016800913563f92004c02d12fa00b44b380091fda3d5c29c851b004e0df400585ab01022c6458e80318f262c7a013c02d1fda0024a26931b0d3646dc99d8081004e1b3c07c82090b86154c4fd833305d9009e05282510639002e305837d09120dcc2d385e3119e1962004cfed0012182c317877f0ece3d5c28d8075246a054c8a040099fda00b428d80c52282513484580272512002498d933b239a141c0b3874d0ed24a1c36e8564801314e4a26908b1eb2499c9448f5708ee0df424485850012170c27e865104ee14cc8c78f4521ca036c58340098a7203148a0944d2116596c004800b0ca2153c9fa90e501b600c40b3c153246900c63b482b506aa290a005d65b00160024a2a91cd289a422c93392890a6214cc282918f0dc24fd4943876f21ca082430280db014a00c2062cf591eae146c03ac30f0d35015e15f8afe805b015c1f7896b2d4a162c3188c21288e4c0c02b83ef02ce09a429c802d00ea1b3caa2407586e613b403f849a805b015c981863118425a942c5816704d214e47ac90e51fda5a942c58531288e4c0c98086311eae00b407091e9231e48540ff86cf239a0dcc27686070e9a01fc06286870a8a4a240068075102e1b7498b928703660b44506426984d2156c0d395ba84d30fbc4a88fec834f14244ab4167a606015c1f781670a1214e457e8957002d059e13481a72606001c9808057053e1b243678afd11420afc1788167123a22342d08957264a0fae0528aa885e35a9427c8b0e82cf015c3188c2121ca4c0c00396a50b16511c980854d15fa0afc1f783eb02ce170447f82f705e2083a1f5d1eb15690a7e3fd96a484d3069c06796a4834f4c0c00380112d4a162c3188c21288e4c0402b83ef06e6156c87284ed00fe126c0628a43066602bc1f58490818b001c00892a5015d01f60298a8480af01f493e924f00ae01f40628f572d4a4c0c003965b0d0e0596244829c80ff162c320846f0cba007a02bc07d018a01fc7ab9301029a495c8ee86312606308486a805712a2492202bc05709da1a943678551240603842f6829f04560f34adc922320ea080c11891bc829b26d42c5847f034e0024003930d1086175c20185190c9103167b38f250c16059203fc07d1fae3fd4305863100fe391c203407f8a12182c7058f572d4a4c0c2c5800708121a1c244855a80fb3fb423e808100fa01fc21e9273018a162c7ac8f57260247a4134847f034e45040048007029a210c29c931f231d11fe4e887b084d3162c298843d24e63d640408f570a1212241be85850a8a2c642a092890c8a463c03a814d0dba450475a9286818b01e48f4861f1f76) (q (ReplayFast.packedGroup 6 0x13e43b887730e6e24cc3bf8a2b29e2079429083ed0aa20a42051c02909d20df4008807b01461dc4a438933071626a40f284b0814700a41a6802900b20ccc008858102d20df4274811501020d4c051813315a5028e05189b5018a052447e85d1080e193c28c8af6818b461c21a918c814701ec1c58fbb230210ec8c6402980b20ccc2748011010201ec2c080290716028c06288c51f760e740c7878d078e0d5c2bf40c5814613a4008807b00520e2c9808059066602042e087b5073a065c2d081a52be1028e274801100f600a41c580590666020429c839d014601dc49e930c8147016419984e906fa0044040846100f600a41c585390b0205a4069839d01464c0406283ab139e047c1ab84b0818b13a4008808100b20ccc29c888d0739028e29c80590b0205a42748545281a264c500836b031d00a6274801100b20ccc1be808108c205a40a6931b01022bf4352839d0b4202d45548081150a028c82490890f9241e2008c05906fa13a401486cf056e031450e820703e20ab41598a1b02fa004406382b50e9e03fc33d886281ff50e4576883d29c1031e0be84e906fa287402c80c728722bb4a3889a500da178c2eb883d19460a343908617138606e44ee9066818f13a41be8a1d018d00462c08169140e1a14020811526c20224203818f0022183c07f837506d60dec1e381351c8a0ef20bec4e906fa28743b8877328e2186c063c37d09d20922062c37d005202dc46e8f84816f0acc1c140478b920bbc4c0809d171100a602c837d09d205f412080291fba011c0638fef001203142d08231062e3e1405b804304ca12b47c781871baa0de425842658cc61b2a05bc9572b8e3fbc7ee8fc7270a22444b98f8f04ca12b405b8ab2862f0264240825126363f52118c66303210316014837d016a0e0c7c24047805209047e3817d06fa13a41c5931b1f6a011c05a8f8504622d14626809f1551011e1c5931b1f6a3f742d085bd062e571c4ab80472cfa224494a860f038616fc7f896b31f3a031408a4317a63609420dec14127c500a601484e906fa287402c8581037a00fca1893610e32063a0dec4e906fa2874128402989d20df450e824102fa00a4102931b0402218c4858829079a1342014c37d037a0e0c01442ef8b92260462541bd848213a41be8a1d0d4a1b4c0fc820d1e4206f41f580a5145a2604846905320ce20ac26a42498706218a120c241084623ec369422f8c2e08bc824424189d24c041be8241263620e410942418a7201642c0816906fa13a412480c72626511ca0e96a50c6200440c78ca306ee0dec120854508ea17a43318742848309042a6867309fe1fe2124c4e909ee4c040be805902f20df43528fbf1fd63f5430f85fb062e09240c389931f5e3fcc3aa800c84933fac7df861f00b21a947c78ca327ca1a7c45786470e9a09243ad835705de3fc218bd3011f7e23142108f8f12ae3e1406e88e882fb0ccc02cc37d09d201640c982b702fa0fc434180810862207c50e831704aa1412218c3c10862087c1d2844303b20e2a218c0b508610fc60c9817d00b20df427480c70d922a4c04083f10c811b26287934b0169190612a8431806a3e121f8c4e900b20df4063843084c71d14325859109de0fc208dc05100d246041a391871eda463205bc9f11a99016632080590236064a02cc19306fa190457e8a8f08d229b413184b90b56016405b84850d3736f4554468ba5f617b2320c88f04c7064c34180d50c82403c341817d0c8203541be8263176e027c591426382fa098a342c83d0f951a0e0c9817d152519ee1be83828c8313a41be8a1d010203547c742638c8213a41be808104c61b243668251263619ec7bc9011201223ec216900a8cf70df433042638c8213a41be808104c619865f5809f1659098e7bc901505664014131900303d60942320c37d006a02d40c982b7142640122fac4650c020bd22e9d4870715173e6e48dc30f3635521e7c98b0f360e4c6d88cad10a20f3a2a5d3011f763fbc7da8fbf1fd63ebc7f985fd0a2b1ab400644a7894e1ca226dc5e313621902253d3010bea175c986800900ee25247d78fef08721aa47cf8fa5001a3e4208bc5a3022d11ae6a68c3b16ee35843268d4488972a6411f8a3a887f129c864441d894612b486543b3972635446e28c531b1e10fc64c436995b22bf45548369161a10fc53e430ba0521d6c81742e588d630dc19c8c2481d303a484f41b9912e1fb2086c59b0371012e086804b09d20b2e0e586348097012c33084e9069a21743b88dd30e72064c2c085b70595012e274804b05ca1074086844b06162a145698287053a006426d8adf161a0ecc2a544db850e033c57e839f1d121a043ef884b09820acc54d44c187662e6a225c04b15a600640258b1f05ca012c0868a852ab21bb442e8ae109d2107414e804b161e263c1a98aca884f30242da8db6883b012c20e810d15c110761e5801903521074025866109d2064c2c085b70c6a112c196942b0c7628ca20ec04b0cc200642748771065a10742c083330c6a06a4213844b95a62a144f186f3161d109e5668a7715be2b641cf86f2883b0b94025801903522c7c5698a9326de1ffcaaa8a8485cb0b9420e84e90b0218d4199804b15c22a145698b0f07660cd43ca8287061510760258193108201f21fec59b0b2e2e2a172c3830b6e16040868192839f) (ReplayFast.packedGroup 6 0x220b3c0051b3606040b392710d7a49f20b3c181000a366c35b86c124e5016e57e805b03c6059a0cec0050591059e0028d9b05220b9c0b383a5066654cc0028d9b0302035406b8491126e24120b3c0b5000a366c62682990851016e0b380051b360b9c0c081c900b60a441aa80a303b2067462641d9874a0764527943b0ed9067614c819c80b7059c00281c90302081450e825100b631320b3c0051b3606040b38afd0476020410b8fc482cf059c57e42178d8e1afc7f2416782ce078e0028d9b0cce0a420b3c0051b3606040b3847f030200146cd819da41a1adc907416782ce1b1c36180e714a2091c84041679f921b1c3618fe2800b0b9c15b81810db6199400240df85821692059c34f01bd00161738167000a0ccc40f400582ce060417382b7000a0a743e280b3069e088c06fc2b70d4e081436d40b3943a2bf415b811f0ac2078c059864301be067445340b3856e02cc14b863705e1078e812909f01ba443a0b3c2e70302001414e8167069e158408f8afd0102100c7cd416782ce1954331818105ce0adc002829d0f8a0ccc57e808103c6308411041e395fa261c44980b50b4a078c2b0416783020b9c15b8005053a1f14232400585ce0adc0c080050db500be01e8056800b06041738217056e0ccc0d48167040a07e450e881f005e015c201827720ee477c86b80052409059e173818106660adc0b382272c321d02113c2171061059e57e8333042e0adc4c388ab016a05144a0863f02cd085e15b82f3042e4a3c44a885b05de2bf210bc079056e02cc31b84170e2a0ccc10b8227069218fa179c07926361d0418a85e685e350e4a348b8705df255c4c342e7849e064212ed0dd21a210b486b424f849e012c3e8424f83022bf43e8824f019e0452127c0810a6206e47f084c700ad06e6331824f0b1206e40d2424f8f961db41948715118e27143b5418180221f440c0833317d506066d08afd05ce00446cd84b907fa2e2c0c08cdd049e344443d8dbd1d723132127d5cf0fe24a6443d825c830306042da8d8a83030d445c58afd030201942238d931df61fc494c85d5035906060bc8d110776232c09781811b2604243358717124d00d605a824f006a40ea173c01105930a446cd42a3a1521b0c85242919b3e1e4c6d0428d89b2027cabf956884cb18c41b9424998d602745d342419546367a10cc49110f23e3a083c1070e561d7c5ad41e58b16086410a82ab0a91069e5d182f1171d063e2ae86930e5e12a44588c788257252c5f640578256064c15b862300ad04ae008818f0e9a160419980d10d95015e0088057066604ac151824880af063c095858b0b6e004414e84050ab60a8c3a68193056e088411285f5127618c4981944703ca30840d387052cfe247c02b8afc844b1d340369471051908860c9829d03c21cd4273876d10624d841398929041a081450e93af05fe1c740948dbd0f22274a095c011044a5a9411085b91062082c120881f0256287440e4241831e004411296a5044216e4418820d0ef20d041998a1d16d62b5c69f809f0251088611082410493063c3a686ca848300440e580d084430894b52801106660884b5396ad236e100c85882ed04631aec2364221831e0ccc15b8225035208841208231069252dc6de86af064909060c785eb028e252c8ca423180220ccc15b8225077e0d24a5b836d064a0c8c176915503f206d4583422186660adc3a6862f04421d14a018349014619b406a84912c4908860088333056e182c110948908e21d14af984470d2a2512112c01115ca072c0dec0110ab616dc2c485f5080a2bb43b6418f802236d402580cf034a063cb5294490c0202cc0e585b6831f36d406781a50cc600440de86350b022b940c940cf809600442c5829d019e1014201818f09b607942fa943928e2175c463832083cb00449818423288e24420c7c04b0022063a0dcc01103c2012c378869d1e42395c0dc8740837b004402582f500820bcc45481b9840e1dca0d2c04b00221aac0c7c6630ed905f6382868a829b160432941358e22047a069c041011201ac108931b28aa142441e865081930ccc0a340c786664ebcb2d944726c2051c2c585b7106a161c04080d513ee235416c8f8e818b0efc94b8daa81470ddc17340598a360ccc008948d1fde14a47d7853b044a13ba014ca0b1ac10066276801181460314014805909d2006419980110102118406480c70b7d032608a96a5150a2c1c13b9133021e0e743c68aca818f16040b48677052218bc0de40c589d20df400c86cf0022020406285a1056a02d447c83ea818b13a4051805906660b2400840a38cc60062014c05906fa13a400c83330a720044040933b014600a40b986630739028e274837d0022020400c933b00b20ccc57e815313c21d3c2a9922106a60e72014c4e9002201ec00c800906fa020457e912b085e1204899902712ae4c4a00cc05909d20df4008808100f605a40148019018a028c1a988c72cc6174a062c07b018a0d4c3b896630e6e0e2ca0688e2818b0204051c11f13c244fc21a843b1d0e44cc0a6912a803300a402c853909d20df4008807b0b0205a405184f9125a03141a980192542147c34b85ec8033016401480a3125a13a41be81690b02004403d8539018a006427c87030e261d944f9960f09ce2e1c0c380c90da60df4274801101020a1c1598478818b))))) (q (q (q (ReplayFast.packedGroup 6 0x96012855a80c31d3c255405f86820ce4682833f199a1d743a68d5900be222c44080610f1a359c0f5839c80c335543758b7680bf0d046ac83391a0a0cfc666875d0eae1d843a6832d00be12ac6b083b90e121e346aa810b00c22ddc09381d30b623532085c99b0a06042a030c3c70622457202fcd591a0a0b0c19682111dee3214118815102622f641e3915d16ee10f4aaf80bb00be077c57085e90dbe01847a48d6708c630ea118cd59051e04a4332918c842300446ac8127051e04a4332840d24e20bd46a69333094a438a0f5c88b0fbe2ddcab2936d02120e1c61d41d390fe1baa0d9c6d71901053e86694012142053c85341af80d2061685390cd029e428208dc83d1052250c0d793610e0a1f9c16040fb83f207ac3d388730e76211a01cc03900a207e4106820b09d603ec08d96a70352207c45a802b0921046e07d803909d608ec276823081f701441058039041a046c57380fb03f2081440f802b279202943c38c66823700e4028820d040a082cab840fb80a207e4106820b09d6155ca5b803989d6014400181f9040a083408a80fb030a0c9c2ab80390ec61e2c1f04039860a06141939187230245dc8ad91650ec600e49ee83f5232503ee08a805103f20814106820b028e046c8c3918122d6456c8b28411007206cc40b931701f6463a0d9c6270ef60964472411b822a0d6c08d91a923e6481c8ff91d30c0e0cec01c882682e7461c7d7842f230104b648c848c811b170c055858905ea0044035838b0a360234096848909d902363b583c305ea004458e80811fd63fc4046897c82b31df44b682b5091204b2099c2f50a720e2c2e184e709fe04cc3b88159056a183c32c415982661dc41c582f50b860024273850109fe01ac28d80012c9205642b7877100224ca40b94159a6e60bfa099c38b05ea139c2be93ff00d6146c29c801102b206cc0e981330ed5074e1a785a68367056427385010afa4ffc03582f50a360e2c00085c30a72230c994876b07860bd4004801102e705cc89f91cb25020b7467e41738d6e0234490914482b30e2c17a85c300121b542a78539002216ac0b9874f0326061c0ac86b7163224840cdc0811f3905668448feb227e438c06d89e082670d4c461412da6b2183c2c2851907bd02ae7aa8e05086a3cd2035cf531e6610d470140518716022c08a8051050e06a41d394b712020ccc035880d10ce053c3d78829021e0d3c5e1812f1975022e1c5808b09d601ac40688670156053c414834906aa098a055c76d0716022c275886700d620340288287002204c408d80ab052d046e0988133179610ac14d8a4a811701ac406876d00a20ccc1c5806b0022022c480812d023613b2096c38b10ce053c41481f5050e1d341a9812d0eca14b409bc7c313c20a6c490412d90ce20dc325859112de18842fd800c824b17cc57381590879046e1c5876d06660494573811b10c5049600892a50b4d046e3b6833300a20044092408b86660e2c14380110156046c0458ae710c604964fd83d10b59046e1c58a1d0522218a055c38b0e9a0d344148771029e219c08d831f035d022e1c383c70666004495284390d22022c50d80ab087a04dc03489da811723649fc950e80d70e2c3b694010e0a1a5c008878d00d6246c2d3406b80a20e2ca00806b011609cc14383330bde0d3c10881b711f21dcc131408b83521a5c3c6870480a3242c1c582bd022a01740fe838b280201ac139820710520144092808b05d625d421691e0824b461c216918081171a7c457838b040e20a4139805103a617dc045861d0ec24f42045c38b280201ac91f812523c101461c5940100ce226c035805123964994926918d23ce066c30380390e62205c40d8859262e38b40d9822b05a2252428383f708ee57fc096886301161eca02ec2bd022a0e2c485820703fa07c441482c9058a13ac9b081870292226c182805d038344ac216913280bb070491f91bf23c2388430f805d27b10706216861d082646e48ed81c127a90b261c592652396493489f91e71c42053c404918d0d3e4d849ee830502910af61c5890b040e20a415e833309d61f64162c2c1085a1fba160d181029e44aa15ec38b121609cc1999401040e20a415881f107a62b9c34b870510c61e3456381a9046a46343b0811a805b221c01687d4852f268460142918522366c58c809f17450a464fd824713ca130c26b42478f4259620f1c24703c508de57382b30c5108d6098813314962eac04e8b2483c741dc83d843720dd04a6008840d046e078c11a811503522c4450e85a1074e12cc2c18128848f42042169070846f078c206801100b608dc305967d081a0044219823503522c442d084b2846f103400882f483c7078c11ac27700ad08ce11a8233046d08d611a91a8844f38147ee82771b5a4c8c6d7851b0a325aca110c4e30f51085ea2a8eb50589078e08a96a7035107661cf8d5e83933fcc217926c829b05340c9419d8ff6521a076c5b3017e334c9a488030ac65282075c333056e0044888913701d603b407290271f3a56a485041678666127a061c0c30526274a061c28713a60a64083834902ce060437c80c306662fe20c0c32d088237146348caf057a572c1e0821f0fe20ccc66f849e82cf1bec3c98d1d19320f0410d833317ed030e33880c280b711744184005833a0b9c0b3805b000a082c33382b1060e) (ReplayFast.packedGroup 6 0x2b6c26d834d06a6000c19680d3024e237ca0680770a82204c0c481390dda2e1c98685d701be4c8c521801b0dea00445218081097200240658e0f099e1aa401483ce8197020400884ed0b16142498085850b5e122417e85f10f6a0c3c67d81092b2e0554143852f1ac1006e0408077170e162c00884ed0312049c98086ef050a4be40658287070a020c2d784010be21ed467d810902aa1fa429787df16e2006c61a40df8b160044276930109b60d4c0908729050a0dbc3c740d3800600442c5835503264c041a980d30ed624242a685cd1e0e04844ac83c9000e10f45c380bb01be05dc0a484f7001606ec0cd8b188377103c35a88db13dd05261aa8003029105de0bb821302930a1c004801102922c6435486b724fd052600884b901023fbc07a86a90fb61f7c11d4121a60200441aa800301ae037c18782b902ee084a06fc0030ed60044276858b09b60d4c1aa874d254a290c04084a681a7162c00884ed0a120d540c98adb09b6000c3b2873713264c3406995890026001c24482fd079218540dd830e81a715140c9837b2b11010e27685f48007052406982090cc60d4c1aa820d0ece162c001829d03ba064c0688187023e10e406f40038ed208341aa82030006198c10486570efe020456d812104661da42e0866306a60834021811f12423e72119c58b113201d42df933b0912126400486bf0466319a0a4c66306aa1da4069858b058a0344521412184123f1a069c35503261d9c3b4820d06a6080c1a6866306aa0454b5280d304121604090808102920b1627685090f12290a0a4c6350ab620c4284840482430b147e340d399f62c640408af31fe23ed40a482dd27523e72021c209041a0b142c58767075a511c981854d000e23841a981208047162c284855b0ca614c44c680850086000406980228087162c32982c9023e010c223950f02f90b26284858b0ab6194c1648ae7059e285c9a083bf0e7606bc3b842cf8b16194c164881f01461a9435f86b505d64b1c16742eba8fe124487342cf8a12126c872846f0922244c20c802a859358dc162c6bf001106be1ed83a70e8e021400085390a360044469833303f2195c1608a4728725804394876f0e764d04199881f005612440a7c1af029d0b0638a8038810b0dec19540018a72146c4c680a30022234c19984ed09121614000881f03f2115c32b802b09f6007c06b942e800300444c685390a3601d427685ab09121614a2680090a72146c4c680112c6e12c435f81031632021400084f90a861a9c16740859e8a59d200ac087010a005215ec4f90102191441e85a31fd50abe23487e2852f16cc09881110b2a1e941ac810b276a1d4c1af428f8f362ea2135c4f50a21098e06b92c9078a2bba0eac1d507d9094e3168252847f0d1408f41d980ae0764912841d245d0766478843f245102be1c881d88087010cb4a80ae8477370c6b0957d174508c6b158f5e842336c43d08d4c8307060c3a684ab0a160a7408a855b0b020a5c2758aed02620d1c272918883071d344fd808103063f820efcc67052a35820c1c9d913f503ae26f87bd1b59018627a8595047e04444ca8d6280bf135c0858dc6804b017c3ae832d00c20ce419f80250b56004414e818316be047c5658cef022203aa0c1c333056e111c1d18bd51a422b4c5b38d35137a0f6c2c98efb022231e41d887f10fea02f494c88832956060a030c06103be0ce469741df80c21e4c01283390b5634d2077c21d013a1ff2030c74d01de009419980610b56176a030c02501de0cfc0308acb1b7a111c55482af0359018601280ef067e01845af84471b7a0c240d64061804a03bc19683bf067e1e4c3a685ab19fe36f422382c300c2208a077c341065a358419983bf16320cfc6018cfb174636f422382c318ce018614381ad043a02741cd80bd01de09ac0a987f10035017e02f80610eba1d5c19c833f03be08441998793046208ec5af8b2d1752111c3c681ad10a62e5a11dc74d1b7a08ec4028c2317661e342d9813103a6315a11dc7930e9a0e6c08582630062176c67f809d053216cc0988447035a08ec2b84263874e52dc14381ad051e1e34565826317910a3e5878bfb04c702742b885b3026208ee05e86b302fd08c62d581a8842333ec58c8dcd0666111c3a682111b861e3417d8ba31bbe36f40d684591045084610885b30262074c5d142119656042c6de839b175d077e69787931a4a330469a8aab06661e3463c8bd510a63482085c9830dd5018601280610e9a1d143b0875d02161d5c19682b706660efc19f844707b60e940ef81a919fe2f245af8acb184604c49b686650fe204a4444828e83bf0adc0a8c0110db5042e3a6810b02a2199400892712502015c36f9403291218ec93f84a324c90546285801102520674201925a82170c0436f8011291242c436840618eae018401285a1065a0ccc15b96a7074e0ce41ed80b5077e03240858b1115a21824525903c8217240c8484061804a1d5c3b0832d056e042c1df83db06da0c940308129298649b2085c33903520ccc3ab80c917aa04c48ca40618cca4a0a012c33f06720d043ae87611a0a333402f80610e9e0544008829d0e9a1cfc08580252502077c0f5c2ad0c450096008858b0049077e00892e70bb218ca085c0110b16042a0a8c7610eae0d0419c8d05067e333402f80610022162c941810b8cca)) (q (ReplayFast.packedGroup 6 0x39c0278bff11ee4b6413b841f0335013e073872d099a162c027815f1731013e05f80e7099a162c02781bb18b214a475c85951b7106ee073872d099a057e669880310d2072c96c8873010209dc3218020809f039c0e583a5041e0ac42c581cb19a6200c3dd80bf0e5a16046d58147009e4b6425b404f8262133434686b5081e45a4027941d0399039e0f7820f19a6200c3ee85810396162c0f7823303760e940fd820f03d2051c66988030f761ffc3ef8131099a16a40ee808102be084c95284e3004e45a40738e888427072c2c581e70481057e05f8733013e057c6c3420f8b1615a432841dd83f606ec11981ef017e13342c585a90d8a1d2c078809903ba06a49528d9483bb1d2c0e583a5017e162c66987ff0fbe07a412092a5004e5594ae78109041e077452683c118e1083e196823083f7072c0dd83a50466072c2c581e709b906ee11981ef017e1cb4266858b039616a42ba81fb1732334c09888030fba2d1414c881102fe53a49f9809900f602045c584dd169a16740dd834903ae3c6c10741fb83de1cb42c58213053231ac62c8aaf03f606ec6114213846607bc39684cd0b16072c10982270376087c1a4810f067e07ec12f8c58844f13342c58226846707bc05f84cd039602561558094844f2abc04e813d0e1e04c469242138b16373c1248212843f162c6118cf1013a084e098870e812b1a940e5858101aa035c04a82018a3643820fdccd3026220043f58a1e83df1cb42c581cb0b022ffc603872f17aa06ec5e4833f03ea07bc1438b2d021e0e5c0fd82b1176507ee26681cb0b02193404e8beb0f9e02042718349245507d635281cb0b020e9c17d41ef8b02301c2c58bff0e5e2f540f4c1cb03cf0efc0efc34903bb0f6c0e541bb83960efc2c58581095e0e8c1a1825b2342079c1ed41a59b3e093c3888319140633720cdc51b24b5064614c85668313160406a8491219905de25d883a829300442268264826f162c099c0030df904b600880d082431f0c1854105921a144c4cc8cfa81bf0cec0d840d3802234ba067c36112720ad2066c0030ee5032e05580cb124a2ffa065c4ef0157051c3a29194814b012c067800d0349026e21e81928017185c005907e80db16dc2fa406b9f76231421e404f817e2c9a00fc0110da10036001933b023a1dca005c5330321001e1fc80d88007000c003800b05ea1db41aa800d069a0b2c020840911522bda006c003000e002c17a876d00822112005c00b001a001c001832d003e013c055806b071614e428d8193079210f400c84890b0a01b499181590dca04ca036c01100da02365bb828f174501b61c5897d091202ac0358011148602047f586b7015e1f1c2e79321003614a2027c01f000e000c00583d900320e2c008848f013625f200fc0070006002c1c5883f015601ac006835506a60d3400c806d003e013c1b7836b09120d341a9835500221d9415a83af093228f434381e91ade09f2027c38b0032122441f876b0c1e013c952808d0931013e78d83af129e2344027401f86de0d4c1aa8007000609c41528275075e50bc1b38701056a221400f406d80d602ac00c838b09120294137806c814b041430186e30dce1daa036c38b107e0044036824d11a202943588c6680db4af478d400b801a07d41038003000e0d541a9834d032600442c083c900da10f413d82a104e64d8410f80411216002c406406d819a50c4a008041101a01444858565026d00360068a1b001a001c001838b00d602ac06a858100320ccc0368353025901b60018007001a00446ea838b00da22a415a8353148610e40cd406d801a006496d800700060e2c24480d50b0202ac03593210a5225f40088f450196006e4be806b071600443a68feb0d6e089a006c011000e000c006838b0032123c4be801b2776026a00dc003000e00440068333071600644be848f01360ae40f781fb254a01b420a801a801b003410381f500da42ea006c3550019026e437954504c100360088003001a0804103809b0032123c51e80a50c72304c90986b72429026e1a9800700060144485889b10da159455f80dd10c64fe43828069101a153c39e8438801b0034036c01101ad003600380030019006e3a68f8f1fd63efc7f78fb50c32189435685fd1171003600884ed071600442478abf010217c47c78fef116e3f72003c00300360034008835500da001c276801100f23eec5769449290e0c3c952874d148602047ea8feb1f7e3fbc7d78ff30bf61452003c01b06aa0034462801100061d34503809b091e107ca248421290e175c00384092646290c040854b03f65512065c0810cbe272a04dc019001901b600d8355001a3eec2108013000e146c4ac8192801b006c03680090006119403c8fbb290e21843a68a0f01a6275c35c85f71fe63efc0068fae80db2bb400dc0030b160d541a9801b0196037c503883d00da4fe4334860528020344173809b09a6027c2b58b968137278404d8b0e81bf006c00185f500361ea2069c9cb1fd5032e2c5801b101d0136980836b06de132c483401b8b16004427684db06a60d54001801b040e20f4a38943900da23ec3ba94010ed6175c39492a5009a002c4f6807783be2c62026d11113c2416c09d809d08e500a6036940111f620f400884ed08ee204c3cf86390d6246a449091172226407402691148037162c00883550326) (q (ReplayFast.packedGroup 6 0x14240028a1d00fa09444c08043204d015600684b104160ccc0d783c12aa612440a784b0808704ec4f082991241003600680070b6e0292006c77100aa0034021805d0652014202ec05500862874006805d10c60e0c48a82b101f6046a02ec77100aa51c402140598cfe0e0c845831d204d01563b88773002e0ccc02a8147290e014475a81bf0961015600b83330ee21dcc02a9341103e51c41f681bf1136543c248891515cd015602a84b102fa3ad429f838a80ab4ebc2a388a90715005e00380170e761dc496c8677000e005c39d877125b2067c32e876f00aa07ccb05872909b6580202ac0170e761dc40cf865d0ede0efc1a580c50e520f5c4564017800e0ccc00b80550ca616dc02c881f072a035c02e4059800e0ccc00b80550b6e016415580d701aa017624890e70a76429a02cc0070666005c25880550ca614242ad85b7088e263404289450a2e1a5c08f891901ae0354248887900b101560038333002e0efc02e80550022034415b804b0c6a198c0dc83030f8a01e4163405d9b7a02d202acdbd00a9016eb03813480ab0ccc00b85ab03520e0c8458195026240da00bc01700b6199c02e4017800e005c02d865300960e0402a8b1b08aa36f404a951102d6040c34880630efa142c1d38a012519018e1c08491060e439200bc00700b6194c31a801700d24b64333951125e6116a00bc0070c6a016c329801680b7001c17683bf04d213ac03180910c6a102402d4017800e03440a282ed00c6102c00b800481230044199805509d60e0404880958556075c015409181ae12444a380659f1e02042c3405d85da01740328771063e0852031c3bf0cba1dcc3b8860f0636018a032c0650c1a18443b940659b7a071a02ec05505da001c16183a32b1e121c22383bf00ba194c205866700c726dc1c5405d850e02c4286840903fe017202ac2ed0d2a019405c404faa660aac4fc403192462452003c58b0ad21944003803100a6162c2c0851b00aa300c09880bf009e13f40d0404f80aa00c42c08c0300a6001c5d18cd30ffe22043ef851b009e15cc03180990bba3a246e18ddf01c656ba031c5750ad2125438d83ef1b861654088826a80ab072c15b803100a6001c311804f8a36131c2c58081009e2bb47f0405380ae36c2027c4c71075001e018858b039616045888a93163204c400882b7150a001c094881908065a9c58f839f009e304458e404f83961604549858b1622009402a8acb069e2aac0c4400780622c640e58a85056e1604549858b162204c40258b1d052e2c3c0038afd0b321324565844714c202aa018c58b009e2c44583851b00622c7402984c5026e20ea029c1cb0b1616040278b0715262c44098851b01220e040188b1d150a058c2d485c700a62c3c2ca811102f63a1489b90a1163e1284b5686ed00c502468c486bd231d00c602781cb150a02441ec85811526162c5888131052e2c3c018802522ed00c62c58a850b020bb40188acb27520cfc087911e80631e340184053839615d42498052812302442c0804f1526162c0e58b11026245ac1768147150a111c56593a9021e4442048c04f0396024434d81cb01220efc143804f160e1604549858b10222afc4a2834903ae0e0422f40918b02013c549858b03962c4409886a5028e2b4c35a86c701222aac565861306622c741aa91768123160406a80d709220802027c58b039616040278da717ea04c404882990526313c64a83a51b7a54cc05585eb1b69024602781cb0b16369c5c7851b0b022fd40988091012a039c0ce82ed028e111c67293a9021e443a073c6a50aea13f424984de81c74a943c688d6812b162c6d38b8f0b022fd40988da5022245ac3d591108123013c2c58da7171e146c2c08bf50d4a15d404a84fd09be02447af87ff0fbe038c62792a5285a36dc77d8da481c72e3c28d839b0c9102460e5858b1b4e0f4c5c7858117ea04c42bc85770aea15a42b9849101c60a9c627839b066e369438d95af07f2024446b82570a4d025602781cb0b022fd404a80bd0359025602781cb0b16369c5c7858117ea04c42d4817f013a0ac4627404f8396133407380bf012a083c098804f0562162c2c0819d0702146c860404f8b16072c0738131009e334c40087b9125e0a1c04a83a5017e16040b8828703960e942c58581122e051c0e585812a66199c06a82a2812b039c2c581cb01da025414382990526316460b8cd307822aac5a287ff07ce308c3ef95cf18d9025607384cd0b16160404a814702be066c098819d8a3645a20cdc0e70b1631645cc8d250776064204ac0ed01ce02fc26681cb012a162c0e585812c16146c0d490c102620e048b440ed81ce013c266858b039616042d485750196057c0cd836f074e06a4669813110021ee449792ab01da1a34347819d0e1e19b404c83830e3632720cec2990cda305a0cdc15f039616042c5804f02e3079c065415f8396039c05f84cd0129039e02784cd0d4a162c0e5858102be096407380cb03ea06b40e586a502be0f040ef415f8b02035406b879d111e0802073c51b03960d54073858b0b022ffc02784cd0b522cb40af866712561794376817117f6074c0cd882f15d505c61f78581165a072c56483f92c0e2f245f586611812043c234867902e1066e93881d10d5a49d20afc569033a20ea073c04f099a146c93c404f899a162c0e585810e5a) (ReplayFast.packedGroup 6 0x19e003801101a2156c2c48013008101561e3806a808f019c034843c8083005c01ec90f1aa900be15b802f022a001c02b8011037a16dcb528176805f001c159802f0b6e02d2017c011053a00bc0038057055a0adc1598013002e004406885b709760da41d9808105aa08947c1402f80ae0ab415b82b30026005c01780470d0a12ec01e8041023a0ad41b4404180220a7201ec013002202047c1829d05a900be06c80110079004e0098041002216e40174013808e010400986550a0e004402b93032872511c61084bb0e0a255c4bd8209130e2bf415f813e808f001c2db4041800e004c28385b72675004e0038507002e01b4111804728aa1f2c0df8a0700824d8420480892862175c2ec829f0026064c4ac843d0d460f1cb258357112e0152023c0570a0e01b41118011010a12ec89b800700220344042811100fe2d1403c806d143a015c25d8507002e0044b1e943904f2078c0028681008d01fe03c806d010a28742838223002e16843868725277206dc17c807e80f30214088811300da287402b84bb0a0e088c00b801100f20acc2d083a10ac2041c15f924a80f3141c0088057010a12ec0368a1d0446257c0cc83b9016601e2042c06d002208dc24b407f802e01f6088824a80f3005c02386170f2e1342036c007002201b203ad2c704c501c600080aa80df0a2c077406583560b5a031c0110f89016e00080ca80b3015c108405580220762027c4e307f501361c883888097162487e404380221b6201ac6e109e1005e00385b7002d00ce003812c8057142424d40239a661e5c69a4017800e004431a80a4801b0b44000811f0e4a00341448017020e451200bc01705a2003414480010e4a047cae587f70fba451437c894d0142059c00082d10512027c08f815b035a008c05a8c6905324072011c00105a206b4657822b0302245200bc2d1001a0a240008725023e37146c88dc1172a0cfc2cc8017015244941a48d1e802f0b441448d91172a00046e2833f023e008c2ef8017035a0ccc080402380020b4414c82930186315448a8c9a802f027c1469109203a01ec1a48333145e58d2006c001001a005c2cd80230b1e00ac0028679015236f468d402b85a21bdc03880a08047166c7a687f710e20e64000810d000a1bdc0e28da2802f00340008b930f262e42006c6fb022600041688725023e4512000c355000e005c00683330056000401186532682001c32980d50c6a124400880d71f1e02042c390e68047001c0068635002200ac00b80010192035c19980d52c0e13b451785c70f6a11544a3800500fa12440d38f8f013e008c8664001800e00ac006833301aa18d400896070002194c019874901ae113c22684b11592001403e84910386439c01a81a680670034b0381a9000e003431a80110056035c000865306660354b038017000a01f424884ef215a06143ce81a702123d7c9f09568800300ac006833301aa581c01981a900021dc424896a511690006019800d2c0e06a4000802b066603543b194870116149402a4033801a000438b84f9107a14f42f64001800e003431a801109da00ac2c4876f0ee624cc317800109f228ac03f80d711490006003800d0ede24cc3b9862f0efe0ccc31a9607002e06a4a4380010962273413b894b1d3a01d40b94001800e00343b789330ee618bc3bf863500220ccc1058001058100ae199801700564cbc40996190066207c555852a8067001c0b68915001a005c96c86672a220aac55586df010a08b4047863c8057001c0068589002e00ac96c95110556013c36f8933131a1e0ca8d952a8057001c01983c1001a18d400883330b12005c1559533009e0214015804d25924b1c0ed87490ca250ac27788b3000205ca019c007001a18d40088589002e032427c8033107a0aac027898d16161f32019c007001a005c06484f9122a18d42e387b50cd611542298f1b03c9003600b800d0096010c9ba803300b20f041558aab01460f9c24e88130bb20a0202cc063000e00cc00686530096005c1998a2f2c3e035c8738587034e25c401ac09f201d00ce0198333006a03540318184806b001c02d8035001a00cc258808700861dcc329804b07820aac55583e729ae0162031c3330921016e0198333122a035402a4035800e00cc199800d0ca602d4287891500a900ce00380430ee21dcc0068653002e047c382889306660bdc555938b2a7e08540d682b1010e3824b379617000e171c199805b0ca6012c03181a9006601940024033866600cc16c80bd0aaa00d2032d00f046a011c4c083ff2155018e0038653009613f4ae184910706403202ac4910309010e333800c8047054c7ff400d801a16ac33180230446047c382821707460ccc00b92fb0cae56dc02181a9084a27340b982770255010e32b930d002e4bec0ea96550431008e006865d002e010c19993af0812008c00b80550666204ca2382ab01ae1244032883480bb001c2be80a70efd008e006865d0086005c02a833301920214b1b805d0a72018c037807900465a0c48a80d7018d008e00b8043001a015419980c90cba4ebc2049637010a017429c806300de01e4b3a8b19004623341d2891504a501e6517967500f9018e0038143104a1124489846f09d9017600380170666156c2848a2f036a01f202ac069066656ca021c0070b560034258820b040a285c35380550ab6)))) (q (q (ReplayFast.packedGroup 6 0xe6c04e814f0bf2031a0a1cdbd0285018e26b806282b3072492a41538a3a01fa0a8c6670bc103f6055947301f9017619d83351371004e22a82e8801b139c02e891308de01aa005c00b001a004a0a7c19100250416005810480ef002c03b414b8026002c15e414780160a420a2c00b08d504fe00585ce815f002c0574007800e0562075c00b01d6004a09ec00b031d01d600580748277002c0c14039801600e209cc00b04c904de3a88012826b002c40580128263002c98c412d8e66004a095c00b097d04a600388ce8247002c27e40d1800e0342090c00b0751047647680128237002c17d41178486004a089d2ad0025043615d8012821712dc0094107801614ea040c081002503e600580f88207002c52d41018016248207ec1c5002503ee241801281ef4fcc00940f58f9e004a079c00b099d03c6005882281df002c2dd40ed8026002c2d640e98016169a073c00b09550396005812281c7002c18340e199a6004a06eca050025036ea89801281b3205400940d7867a004a065c5230025032637f8012811b002c04640c785b6004a062c0071185030e49a8012818322fc00940bfaa2e004a05ecd87002502e609e8012816f549400940b3a81e004a058ceb9002502ae7308012814f03d4009409d813a004a052c2950025028e05f80128143002c964409f8182004a04bc09f002502560058d608127002c6ef40918016370a047c00b1bb9022e07b8012810f03c4009408581c2004a03fc00b1a5d01f60058d4e80f3002c691407380162f5a037c00b1ab901b60058cfa80d7001c2c24069801630d2033c00b18cd01960058ba280c7002c5cf406180160ae202dc2990025015e14d8012809f1334009404d8526004a024c00b01ad010e0058d9a8083002c6af403d800e156a019c8c11acd00be0008ceb15563262016c24900250056009800b1429004e0098ae1001600540168afd16322c1c542864d0b422aa2016c00b0059008e005866f0d31007e2b28050802f002c27c883d022d00560058015003e0f2c00b932313f500560058015000e007c01187110c56000c565811f13c20cec88f40238016008a016c3cb1485008e00f83cb13f5007e0098ae0802f002c00acb19147e004e0008b1d002616ac58f4013801607da008c0070ca5002e00981eb0066018c0058015000e02640168193030e049c00985c5002e00441ce824b013e0104173811104da008c61c833700f6036c0744015800e00cc00581a900c6004c2e280170496010412283ef0026199400f802d002a002c009802f04da199400882e1009e024a017c013002a02d41598622802b001c2db80148047001c01680130b8a1994008893f0b9603f405c8e09009208fc4b282cc802b001c01680130b8a19940088015127e03f47048464802b001c019800b0352018c00985c5002a1bb40118017049630e4085803c8047001c00b80130b8a00cc00a963d0016500c392802d00c6064c0c3801105660e1c1ce824b0046405c84380e520c100560198063002a0acc1d08017049600bc0889026805f001c00b80130b8a199448781211aa10056003803300c600b409380130b8a005c00a824b18724ed401e4015800e00cc00581a900c6004c2e28017002200941d98061005e005403e9024805f001c019800b0352004c2e2801700c60ecc1e6802e802b001c019800b0352018c01681270026171400b83b300c20e3c00b839d08fa092a005c007005a018c0c981870066004c2e28017002208843fd8ca3027215b402b80430566016c05a80650e86002c1038e09002a07f404b822907e61a8c3928897009a41b4ace90648017001c0088013002e00b40318193030e1fec11080330086016c65180650e860acc05a80570b8a199423296490786002a032c0130cca00442eb841b06ba0aa42cf406380260adc3114061870602d400b801115ba320461b8d5116e6157c6a1828b043a1654122902508f61ff2026c0070026171433280170c2e27041b24027800e239a011c115002e009c451858d009a008a02dc2ad00261994af9801e805f005c002824b073a06cc2cc8061022220b43fb87dd01e611ec0378c6a805b001c01680130cca005c00886a50ca603440d4802f00b61d1402182b3056e0ab405b80b503464bb40318465135a07f43e9822e80c7001c00880130ca602d406885c50cca005c1f7964907860ecc225909080b7004c3118007005e00b400986530cca0acc15b80b7016a064c1e3843d003e001c00880d10352005ca448073034500be00986650bc617a401780438c46004a016c0130c46004c0088735083600b4332802f855a1a8c00f402d800e00440098735083608840f0854d0e4e199400b85e90bb205443a1828705660adc156819312ba02ec1698465135a01ec0f8830d000a092c1ce814b0f31004e00385b700ce0ccc00b8011005a02d46de8013005e0a7402140138066019c01680b51b7a0cccae389570286001450e80110102134c7d6801309de06a2009c067005a02d46de83330026004414e8bfb025e3482021c3e300b500b600380110c6a019c199802f005a207c0178081002600cc008800509a63e0c04f8b96805f004c587402d80ce00bc03180330022261c002822309a602cc0328043286600b40f180dd04b9019600b80330e4a004401789870446004c102820d23920c4c032802519d5) (q (ReplayFast.packedGroup 6 0xc00686ed001e01240008193002a05743268c56802b2d7c0ae8b96802700243888003001e02d49918a11023e0404813400f8b4200260018007007a00640918001001a001400985b108d2002400787770f360e4c2cb808d02c2025c05f848501fa1fc43fb87f50f0a23cc3f28871106604fc27980fb07de012c348806d02120cec1bf82e2801f024c004800d0002004c2d88003000a001c01e8019011a278c04b8599017e04dc07e87f10fee01ec354887710e20abc07d840d07de23ba004c001011a000c0028001002600241cf80fd0cf20252004c0011acd001e003850b0002162409f808d0006048c0888539226d001e001850b000a000404680970b12048c449853920fd000e00a8003000e0034298801102660004046813f001202040888277001d00560068011000e000c000813f1a9a09dc2988133011a0204088800f9fba088c8994003800e003429880110266142401e800115b6020400180cd00a21c5c2448401018a006c9b0943106f6026a001c6570a1200f4001846f091612240078a548007004432e877f0c86003404080010a122b6c01e84b900d613cc001872d002a09dc2d88021137614d200ac0070002004e6a68009913e014a001c0010a122b6c00880030cba1dfc035800d0a62001c0408507026600f423b876f0e2e031401a853700263f747e68fd502b23e740048413006e17fc1fb885710be1a7c3db937d1c423efc0f68fb4802700e4105820500764d840924007a64600042848adb254a00342988011026600f40038051002600e40fc820b0cae1e3c573836b06de011c0448015087a375413e8023005500560068531002204cc000850915b600f4003805100261e3c1b7836b06da082c0fc803906ce000c0c38901064601d4a17818a80270034298801102661c4408f80811f3a3f74056827719c900360178001004e004400a92a5003a04549918711023e1f0c01480811f3a004c00686bf228100a609a80811f3a2b9c813401d802a009c952802f00224c8c388801d00ae0f3405280e500da2d142ca80810769007601780270022000c00a92a50002045499187110326047c040800d00c2007400989c707ba3e52009c01100060d9c952932304162b9c0668771037e244c237802a801b00bc0008115004e004400a92a500061c44991811f03262b6c0689637142e2b9c0099361028200fc0068029121500361b3850b0846543c0064027805e005406887110002045400c8033004e017404180571b162e3c6278ce50cfa06c419781511a2d020e029805d805e000408a80150e2200cc0138049016a034400c93230326047c02e80ad0706199c81486b72055017608f80b50972010c0808a111c2e019403b806705be047467480d2809301b45af8c230c9a3372022c5a1028900ce0178001028a009e2d08015805e00040228015011602340138005006603f41cf8d66806700040194027805e000408a8045011a004402480270d7e017441e8223027e04448a0405d808a012401386bf00220022024c02f0022020400080150116012464280f3013e02848734027805e000408a8045002a022c078804f00220204000808d1ace045c04c805d0fee1fd43ee87eb014e02ec65187d7004e3414041812702ae04fc08c83711999017600095cf2aca3334084866b09c10056022802f0002015c3cd8db7009e00540908427076e036c05180d9021a200c94c809900221f743dd8849000a03dc47583e518da32cc3ac8cfe802b01140178001022a1e6c6db804f00ae023402e8005002a021408e405d8f36017400080110006278c0434045817200bc0008115008a00440c9800300020234057808706760cd4036899d02a5021e0468081010e20f43e3813e810f02047e64045805e000408a80b900a6048c00280dd010a044c04680af012e166405f811d019203f43fb82870fba0074043815300f60204333809300ce1e1402280a900d9021605d80a30242328c013808d02a6049c04b8599017e0cd43fb87f50fbe21c43f5884b01f603ac1f7808502aa042408887b5027d044e01780f18002064a06ec0b9005e00040468015805e000408a8015000a048c05f811d0fbe02ec248884b194603ac0a940b9805e000404a40a194363fba045c02f00023532017c08b0352057c0478167014203c40178db51bc2013c0518113174d02860bc80a104b2035406e802f056243143548049218d02860bc802f02d60c1405082b1025e058c05190c522de4cbc5a440a182d605e40178cb1122a02e4050892281730ac41d289151556095442a958101321c8c10180b911ea36ca0b5cdbd1a6500be143805b005e03c41d294b71a6500be01781678666046a017c04d050e00bc0b1cdb319220f045558ce104362e32017c12f0d6a013435f86c729f6028c2da87ff100620043ef87bb0fd6264425a80050ab208840408ba71e9a055c017883d1fd9055e040811102ad057e074808b8b56045404580c11b6a023c0af864d1b3d057e2d08c6a80df35240378d430c9a30da075c391098103060318b72811703ac031815f01764a940c980eb071e03b4110802d010203040458595032e371a0afc15f01d7088407592a501da2dcc61b80810736027407a8109031a157a0afd2a503260e3c65180ed00c600b4045c221010203ac04580f50fba0424088884f031a130468e415b80b6) (ReplayFast.packedGroup 5 0x10c00a800f012e028c807801d8006003400d800509c6010c011844d00421a340bc86c9016a255cae38dbd02861d2409e810700e1006e000800f0146009400d801d219600a42c4803c805305e400780a3032600a44bb909e805300141a78100803b003400881228037006c008800c803700040bc800f01aa009400280150256010c2878097025a41940c983d907aa16ac95e80e2801b00040bc800f001a207c0408025097a00140c98fcd069201fa006c081001e028c7c7800100060054040800f0146009411884bd000a05e40c990cd06920d3c106807900da394c871883d021e06fc07f8223038100260bc8030800b000400781790f260034133801d00520014346868f006232ca002c01b001a0014004801100020034133801d00520e94012800f010212f4000804d0f2632cc1f48d348013000400d800d000a003c02780a30b6a00b404c802f10fa21ac25a846700121914040844507de00aa004c00d00360022017c00f0146201c3f080e1014e06a41108080805b003c0278015014616d406c80c706b254a200ec00f009e005405185b5013a056c02d801c8053000c0068804804f1e840004023802a003c05185b50b32025c06187f7100605d41ac80b28043005400780a30b6a032c05e835910fa201c059401d8162031c35492be803700540078097025a1aa435f80cb06b202da00ac0650002099c3c985ab1751004e0008d550f420242007c05300022274006c5ab04cd001e03b805700b630ea001c74d0003000c2d58007000600040b34007800236d400685b301c2200c3dd80a3000e042c05e800980220012003c001174e001c1cf8de0800f00045d3800d01c21ffc3ef80a30b6602ac002808f000e013c35a801107760432003c00100062e9c00680e10ffe1f7c6f08e8902d600b2001c00101d2000406880070026003c004855f00060e6c2d08c368007004c25c80010005004e00080c0801f000400384b9001e3592001c5a101da00b4037800301e9003e3c6800119fa043c2d0839100ae00046da802d18d603d43268081029a367a004c001001a018c1c8805f0dda0ad2003c001011d000e27180808003001c0018001008a0022003c0090e22001c007805319ca015c0098c4f0cfa037c5c74013800e00243888ce5001a1a8418c86ed1b4a057433a8bf4801f001c0018d8a800f00243888003000e00f400c800d001e010c02b8cdd17160e34009833b021e005405a8383189a1a240b7836305061fdc4108667069a587411e40158e22337435083190dda05746c940138006003c0218b8b00022fac11c80db029e1ffc62687df0349003e004932300120ad400980090e22))) (q (ReplayFast.packedGroup 4 0x309445182e508a1005650e801704160834001801702620004012801520da1ad482b4017800219148448015848e0002006c00f00020034009c0090f420512007c5a100150036110800300020034004808102961e840098c3b073600943e34007800200243228025000e484c1039232801b4a940054009801a000c00480ef0081003600080090f2e024a004c5a1000a000c000877d0a160024012800d00e601f409a806902d2165408885dd07361f1c3fa93b500f602044418127020a13cc27a806b022a0fb411087fb029202d450087d30cb60dac1b781ce801b0004004809100ce035c3a7806c801300040018095072200240088043001616843c6806d021e02fc3fa8833028e0d0400380cf0d11002e00180e8801300240008095068202040c98adb00160454006800f1f9a0004001811500a6039c13b878d1fba01541ab400f95da007c106922704ee014a006c00315b6162401e8489025203a2005c00302061a1c0b28003002d002600c813b000100160068005002a003c0bc801b09c6010c09680210d1a002c06a82670b560024071400b82f2064c00a800f000a003400d84e30086025c05185ab004600ac05a8029003a002c036402b800200948034029836e19fa011c005001a006c27185ab0046002c1a7806c80470014006801b09c6) (q (ReplayFast.packedGroup 2 0xc000800d022a00243228081000e3fac09c805901022322003c0090016005400b92a5000d005e0018019001a00240c981f9041a082c07c8131242e009c0798edb0f7e005c9fc88a3013a418200cc00300020034004819303f2083410580f90262015c026805b0af6005e0018115079209fc3df92d1030e) (ReplayFast.packedGroup 1 0x400385ab000a000c08d400786660006000800716ed000600080070f420192003c007001e00440098000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34852 : (runProg 6 (evenMask 217) (s34852,get4 s34852 0) p34852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h118 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z6887,(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),(R (R Z4586 u63 63) u127 127),Z7646,(R u84 Z1029 84)⟩,⟨Z1756,Z5308,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z5996,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3708,Z7010,(R u12 Z159 12)⟩,⟨Z1198,(R (R Z4765 u72 72) u78 78),(R (R Z7820 u44 44) u108 108),Z1198⟩,⟨Z1943,Z5539,Z1943,Z1943⟩,⟨Z2754,Z6202,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u72 72),Z7209,(R u65 Z446 65)⟩,⟨Z1358,(R (R Z4879 u72 72) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,Z6488,Z2973,Z2973⟩⟩,⟨⟨(R Z747 u16 16),Z4329,(R (R Z7355 u44 44) u108 108),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5158 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R (R Z5785 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6722,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z6907,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z4635 u103 103),(R (R Z7690 u44 44) u108 108),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5441,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z6054,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z263,Z3760,(R (R Z7046 u44 44) u108 108),Z263⟩,⟨(R Z1226 u20 20),(R Z4806 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1981,Z5577,Z1981,Z1981⟩,⟨(R (R Z2838 u103 103) u127 127),Z6272,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4043 u72 72),Z7242,(R Z509 u76 76)⟩,⟨Z1407,(R Z5058 u78 78),Z1407,Z1407⟩,⟨Z2180,(R (R Z5692 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2993,Z6546,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4367 u63 63) u127 127),(R (R Z7494 u44 44) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1526,(R Z5188 u78 78),Z1526,Z1526⟩,⟨(R u109 Z2358 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3282 64),(R Z6759 u118 118),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z6947,(R u65 Z65 65)⟩,⟨Z1121,(R (R Z4691 u63 63) u127 127),(R Z7736 u118 118),Z1121⟩,⟨(R Z1840 u44 44),(R (R Z5472 u63 63) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,Z6086,Z2626,Z2626⟩⟩,⟨⟨Z310,Z3813,Z7110,Z310⟩,⟨(R u29 Z1267 29),(R Z4828 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2034,(R (R Z5597 u63 63) u127 127),Z2034,Z2034⟩,⟨(R u64 Z2857 64),Z6392,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z557,(R (R Z4159 u78 78) u103 103),(R (R (R Z7273 u44 44) u108 108) u118 118),Z557⟩,⟨(R u12 Z1432 12),(R Z5099 u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2230,Z5719,Z2230,Z2230⟩,⟨(R Z3046 u127 127),Z6592,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u84 Z925 84),Z4454,Z7533,(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),Z5240,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2470 80),Z5848,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3341,Z6815,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z6980,(R u1 Z102 1)⟩,⟨Z1154,(R (R Z4726 u63 63) u127 127),Z7772,Z1154⟩,⟨(R Z1868 u108 108),(R (R Z5502 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2671,(R Z6150 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z359,Z3878,Z7148,Z359⟩,⟨Z1330,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1330,Z1330⟩,⟨Z2050,(R Z5629 u103 103),Z2050,Z2050⟩,⟨(R u113 Z2927 113),Z6444,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4206,Z7321,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5129 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),(R (R Z5749 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3070 64),(R (R Z6644 u44 44) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4512 u63 63) u127 127),(R (R Z7598 u44 44) u108 108),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5275,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z5872 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,(R (R Z6856 u44 44) u108 108),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z6891,(R u65 Z20 65)⟩,⟨(R u84 Z1033 84),(R Z4592 u103 103),Z7654,(R u84 Z1033 84)⟩,⟨Z1762,(R (R Z5312 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2550 113),(R Z6010 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3716,(R (R Z7016 u44 44) u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1203,(R Z4772 u72 72),(R (R (R Z7825 u44 44) u108 108) u118 118),Z1203⟩,⟨Z1951,Z5554,Z1951,Z1951⟩,⟨Z2758,Z6210,Z2758,Z2758⟩⟩,⟨⟨Z459,(R Z4016 u72 72),Z7227,Z459⟩,⟨Z1369,(R Z4885 u72 72),Z1369,Z1369⟩,⟨Z2144,Z5668,Z2144,Z2144⟩,⟨Z2979,Z6500,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z756 80),(R Z4338 u103 103),(R (R Z7370 u44 44) u108 108),(R u80 Z756 80)⟩,⟨(R u93 Z1499 93),(R Z5163 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z5792 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6736,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z6911,(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R Z4644 u103 103),Z7701,(R u93 Z1088 93)⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6062,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3765,Z7062,Z270⟩,⟨Z1231,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1231,Z1231⟩,⟨Z1990,Z5581,Z1990,Z1990⟩,⟨(R u64 Z2842 64),Z6288,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4048 u63 63) u72 72) u127 127),Z7249,(R u12 Z513 12)⟩,⟨Z1411,(R Z5067 u78 78),Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z5699,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,Z6556,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4408,(R (R Z7505 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R Z5828 u103 103),Z2382,Z2382⟩,⟨(R u64 (R Z3288 u63 63) 64),Z6769,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R (R Z6952 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1133,(R (R Z4707 u63 63) u127 127),(R Z7743 u118 118),Z1133⟩,⟨Z1847,Z5478,Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z6120,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z325,Z3830,Z7119,Z325⟩,⟨(R u93 Z1292 93),(R Z4836 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z5605,Z2038,Z2038⟩,⟨Z2872,Z6412,Z2872,Z2872⟩⟩,⟨⟨(R Z562 u76 76),(R Z4175 u78 78),Z7279,(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),(R Z5110 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2236 u108 108),(R Z5729 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3050 u127 127),Z6606,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z936,Z4464,(R (R Z7539 u44 44) u108 108),Z936⟩,⟨(R u93 Z1593 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R (R Z5852 u63 63) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,Z6986,(R u65 Z116 65)⟩,⟨Z1167,(R (R Z4731 u63 63) u127 127),(R (R Z7778 u44 44) u108 108),Z1167⟩,⟨(R u45 Z1873 45),Z5506,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2675,Z6164,Z2675,Z2675⟩⟩,⟨⟨Z366,Z3890,(R (R Z7155 u44 44) u108 108),Z366⟩,⟨Z1343,(R Z4862 u72 72),Z1343,Z1343⟩,⟨Z2073,Z5633,Z2073,Z2073⟩,⟨(R u113 Z2939 113),Z6458,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4230,Z7335,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5139 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R Z5753 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3093,Z6660,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1017 84),Z4526,(R (R (R Z7613 u44 44) u108 108) u118 118),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z5902,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,Z6860,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z6895,(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),Z4608,Z7663,(R u84 Z1037 84)⟩,⟨Z1773,Z5426,Z1773,Z1773⟩,⟨(R u113 Z2557 113),Z6024,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7020 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1210,(R Z4782 u72 72),Z1210,Z1210⟩,⟨Z1965,(R Z5563 u103 103),Z1965,Z1965⟩,⟨Z2803,Z6248,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z472 12),(R Z4023 u72 72),(R (R Z7231 u44 44) u108 108),(R u12 Z472 12)⟩,⟨Z1381,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1381,Z1381⟩,⟨(R Z2158 u44 44),(R (R Z5679 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2985,Z6520,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z813 80),Z4344,(R (R Z7379 u44 44) u108 108),(R u80 Z813 80)⟩,⟨(R u29 Z1503 29),(R Z5174 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z5800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u118 118),Z6751,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z6918,(R u1 Z41 1)⟩,⟨Z1107,Z4651,Z7709,Z1107⟩,⟨Z1824,Z5455,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6070,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3794,Z7083,(R (R Z295 u72 72) u78 78)⟩,⟨(R u84 Z1238 84),(R Z4817 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1999,(R (R Z5585 u63 63) u127 127),Z1999,Z1999⟩,⟨Z2847,Z6360,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z519 12),(R Z4136 u78 78),Z7257,(R u12 Z519 12)⟩,⟨(R u12 Z1416 12),(R Z5089 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,Z5705,Z2189,Z2189⟩,⟨Z3023,Z6572,Z3023,Z3023⟩⟩,⟨⟨(R Z906 u20 20),Z4422,Z7510,(R Z906 u20 20)⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨(R u45 Z2393 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,Z6773,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z6962,Z88⟩,⟨(R Z1144 u118 118),Z4714,(R (R Z7750 u44 44) u108 108),(R Z1144 u118 118)⟩,⟨Z1854,Z5490,Z1854,Z1854⟩,⟨Z2659,Z6132,Z2659,Z2659⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,Z7129,(R (R Z348 u72 72) u103 103)⟩,⟨Z1307,(R Z4840 u72 72),Z1307,Z1307⟩,⟨Z2042,Z5610,Z2042,Z2042⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6422 u44 44) u108 108),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4184 u78 78),Z7290,(R u12 Z573 12)⟩,⟨Z1452,(R Z5117 u78 78),Z1452,Z1452⟩,⟨(R Z2240 u108 108),Z5735,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3054,Z6624,Z3054,Z3054⟩⟩,⟨⟨(R Z959 u20 20),Z4470,Z7570,(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),Z5253,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2499 49),(R (R Z5862 u63 63) u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z6993,(R u65 Z126 65)⟩,⟨Z1180,(R (R Z4754 u72 72) u78 78),(R (R Z7797 u44 44) u108 108),Z1180⟩,⟨(R u109 Z1906 109),(R (R Z5520 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6182,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3982 u72 72),(R Z7163 u118 118),(R Z375 u16 16)⟩,⟨Z1349,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1349,Z1349⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5642 u63 63) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2952,(R (R Z6466 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4251 u63 63) u127 127),Z7339,(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5144 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R Z5764 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6680 u118 118),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4550 u63 63) u127 127),Z7635,(R u84 Z1021 84)⟩,⟨Z1723,(R Z5289 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z5954,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R Z6866 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,Z6903,(R u65 Z28 65)⟩,⟨(R u84 Z1041 84),(R (R Z4619 u63 63) u127 127),(R (R Z7671 u44 44) u108 108),(R u84 Z1041 84)⟩,⟨Z1791,Z5432,Z1791,Z1791⟩,⟨(R u49 Z2576 49),Z6046,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3741,(R Z7028 u118 118),Z247⟩,⟨Z1217,(R Z4801 u72 72),Z1217,Z1217⟩,⟨(R Z1974 u118 118),Z5569,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6260,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z505,(R Z4035 u72 72),Z7238,Z505⟩,⟨Z1394,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1394,Z1394⟩,⟨Z2170,Z5688,Z2170,Z2170⟩,⟨Z2989,Z6536,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4358,Z7489,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5182 u63 63) u78 78) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3278 64),Z6755,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z6926,(R u1 Z45 1)⟩,⟨Z1116,(R (R Z4670 u63 63) u127 127),(R (R Z7715 u44 44) u108 108),Z1116⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6080,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3800,Z7089,(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1251 u72 72),(R Z4822 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2030,Z5591,Z2030,Z2030⟩,⟨Z2852,(R (R Z6374 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z551,(R Z4146 u78 78),Z7266,Z551⟩,⟨(R u12 Z1423 12),(R Z5093 u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2212 u44 44),Z5711,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3034,Z6580,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z921 84),(R Z4439 u103 103),(R (R Z7524 u44 44) u108 108),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),Z5231,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,Z6803,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z6974,(R u1 Z92 1)⟩,⟨Z1148,(R (R Z4719 u63 63) u127 127),(R Z7759 u118 118),Z1148⟩,⟨Z1863,(R (R Z5498 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2665,(R (R Z6142 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z352 u103 103),Z3868,(R (R Z7138 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1322,(R Z4852 u72 72),Z1322,Z1322⟩,⟨Z2046,(R (R Z5616 u63 63) u127 127),Z2046,Z2046⟩,⟨(R Z2891 u128 128),(R Z6432 u118 118),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4194,Z7311,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R Z5122 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,(R (R (R Z6636 u44 44) u108 108) u118 118),Z3061,Z3061⟩⟩,⟨⟨(R u84 Z968 84),Z4502,(R (R Z7581 u44 44) u108 108),(R u84 Z968 84)⟩,⟨(R u80 Z1649 80),(R (R Z5267 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2507 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,Z6845,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R (R Z7002 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1193,(R (R Z4758 u72 72) u78 78),(R (R Z7801 u44 44) u108 108),Z1193⟩,⟨Z1931,(R (R Z5531 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2748,Z6194,Z2748,Z2748⟩⟩,⟨⟨Z406,(R Z3992 u72 72),(R (R Z7181 u44 44) u108 108),Z406⟩,⟨Z1354,(R Z4873 u72 72),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5648,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2962,(R Z6476 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z724,Z4318,(R Z7348 u118 118),Z724⟩,⟨(R u93 Z1491 93),(R Z5148 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z5773 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6713,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z1025 84),Z4563,Z7641,(R u84 Z1025 84)⟩,⟨Z1749,Z5296,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z5980,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z6874 u118 118),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z6888,(R u1 Z8 1)⟩,⟨(R u84 Z1030 84),(R (R Z4587 u63 63) u127 127),(R Z7647 u118 118),(R u84 Z1030 84)⟩,⟨Z1759,(R (R Z5309 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u49 Z2530 49),(R (R Z6002 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3710,(R Z7011 u118 118),(R Z164 u20 20)⟩,⟨Z1199,(R (R Z4766 u72 72) u78 78),(R (R Z7821 u44 44) u108 108),Z1199⟩,⟨Z1946,Z5540,Z1946,Z1946⟩,⟨Z2755,(R (R Z6206 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z447 65),(R Z4010 u72 72),(R Z7210 u118 118),(R u65 Z447 65)⟩,⟨Z1359,(R (R Z4880 u72 72) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z5660,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2975,Z6494,Z2975,Z2975⟩⟩,⟨⟨(R Z748 u16 16),Z4330,Z7356,(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5159 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z5787 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6723,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,Z6908,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z4636 u103 103),(R Z7692 u118 118),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R (R Z5442 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6056,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3761,Z7047,Z267⟩,⟨(R Z1227 u20 20),(R Z4809 u72 72),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1983,Z5578,Z1983,Z1983⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6276 u118 118),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4044 u72 72),(R Z7243 u118 118),(R Z510 u78 78)⟩,⟨Z1408,(R Z5059 u78 78),Z1408,Z1408⟩,⟨Z2181,Z5694,Z2181,Z2181⟩,⟨Z2994,(R Z6550 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4368 u63 63) u127 127),Z7501,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R (R (R Z5189 u63 63) u78 78) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R Z5820 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3283 64),Z6760,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z6948,(R u65 Z66 65)⟩,⟨Z1122,Z4697,Z7738,Z1122⟩,⟨(R Z1843 u44 44),Z5474,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2628,Z6108,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3816,(R (R Z7111 u44 44) u108 108),Z320⟩,⟨(R u93 Z1281 93),(R Z4829 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z5599,Z2035,Z2035⟩,⟨(R u64 Z2858 64),Z6402,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4162 u78 78),(R (R Z7274 u44 44) u108 108),(R Z559 u76 76)⟩,⟨Z1440,(R Z5100 u78 78),Z1440,Z1440⟩,⟨Z2231,Z5722,Z2231,Z2231⟩,⟨(R Z3047 u127 127),Z6596,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z926,Z4455,(R Z7534 u118 118),Z926⟩,⟨(R u93 Z1582 93),Z5241,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2476 80),(R (R Z5849 u63 63) u127 127),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3351,Z6818,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z6982,(R u1 Z103 1)⟩,⟨Z1155,(R (R Z4727 u63 63) u127 127),Z7773,Z1155⟩,⟨(R Z1869 u108 108),Z5503,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2672 84),Z6154,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z360,Z3879,(R (R Z7152 u44 44) u108 108),Z360⟩,⟨Z1333,(R Z4859 u72 72),Z1333,Z1333⟩,⟨Z2067,(R Z5630 u103 103),Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z6452,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4218,Z7323,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R Z5132 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5750,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,(R (R Z6648 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z980,Z4514,Z7601,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5276 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5878,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3401,Z6857,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z6892,(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),Z4594,(R (R Z7660 u44 44) u108 108),(R u84 Z1034 84)⟩,⟨Z1763,Z5420,Z1763,Z1763⟩,⟨(R u113 Z2551 113),(R Z6012 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R (R (R Z7017 u44 44) u108 108) u118 118),(R u1 Z195 1)⟩,⟨Z1204,(R Z4774 u72 72),(R (R Z7830 u44 44) u108 108),Z1204⟩,⟨Z1954,(R (R Z5558 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2760,Z6224,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4019 u72 72) u103 103),Z7228,(R u12 Z460 12)⟩,⟨Z1370,(R Z4886 u72 72),Z1370,Z1370⟩,⟨Z2153,(R (R Z5671 u63 63) u127 127),Z2153,Z2153⟩,⟨Z2982,(R (R Z6506 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z758 80),(R Z4339 u103 103),Z7371,(R u80 Z758 80)⟩,⟨Z1500,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6737,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z6912 u118 118),(R u1 Z38 1)⟩,⟨Z1095,(R (R (R Z4646 u63 63) u103 103) u127 127),(R (R Z7705 u44 44) u108 108),Z1095⟩,⟨Z1819,Z5451,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6064,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3767,(R Z7063 u118 118),Z283⟩,⟨(R u84 Z1232 84),(R Z4814 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1995,Z5582,Z1995,Z1995⟩,⟨Z2844,Z6350,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z515 12),(R Z4122 u78 78),(R (R Z7250 u44 44) u108 108),(R u12 Z515 12)⟩,⟨Z1412,(R Z5069 u78 78),Z1412,Z1412⟩,⟨(R Z2185 u108 108),(R (R Z5701 u63 63) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,Z6560,Z2998,Z2998⟩⟩,⟨⟨Z883,Z4416,Z7506,Z883⟩,⟨(R u93 Z1533 93),Z5210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,Z6770,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z6954 u118 118),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z4708 u63 63) u127 127),Z7745,Z1138⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨(R Z2652 u20 20),Z6122,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z340,Z3843,Z7120,Z340⟩,⟨(R u93 Z1293 93),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2039,Z5606,Z2039,Z2039⟩,⟨Z2873,Z6414,Z2873,Z2873⟩⟩,⟨⟨(R Z563 u76 76),(R Z4178 u78 78),Z7280,(R Z563 u76 76)⟩,⟨Z1446,(R Z5113 u78 78),Z1446,Z1446⟩,⟨(R Z2237 u108 108),(R Z5730 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3051 u127 127),Z6616,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z953,(R (R Z4466 u63 63) u127 127),(R (R Z7546 u44 44) u108 108),Z953⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R (R Z5856 u63 63) u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3361,Z6831,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3660,(R Z6987 u118 118),(R u65 Z117 65)⟩,⟨Z1169,(R (R Z4732 u63 63) u127 127),(R (R Z7779 u44 44) u108 108),Z1169⟩,⟨(R u45 Z1879 45),(R (R Z5507 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),Z6170,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,Z3966,(R (R Z7156 u44 44) u108 108),Z369⟩,⟨Z1345,(R Z4863 u72 72),Z1345,Z1345⟩,⟨(R (R Z2078 u72 72) u103 103),Z5635,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2942,Z6460,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4238,(R (R Z7336 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5140 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6668,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),Z4530,(R (R Z7614 u44 44) u108 108),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5284 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5910,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,(R (R Z6863 u44 44) u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z6896 u118 118),(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),Z4615,(R (R Z7667 u44 44) u108 108),(R u84 Z1038 84)⟩,⟨Z1774,Z5427,Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z6030,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7022 u118 118),(R u65 Z227 65)⟩,⟨Z1211,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1211,Z1211⟩,⟨(R Z1971 u118 118),(R Z5564 u103 103),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2809 u63 63),Z6252,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4027 u72 72),Z7232,(R u12 Z475 12)⟩,⟨Z1383,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1383,Z1383⟩,⟨(R Z2159 u44 44),(R Z5681 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,Z6524,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4350,(R (R Z7380 u44 44) u108 108),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1504 29),(R Z5175 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3275 64),Z6752,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z6919,(R u1 Z42 1)⟩,⟨Z1108,Z4659,(R (R Z7712 u44 44) u108 108),Z1108⟩,⟨Z1825,Z5458,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3795,Z7085,(R Z296 u72 72)⟩,⟨(R u84 Z1240 84),(R (R Z4818 u72 72) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2000,(R (R Z5586 u63 63) u127 127),Z2000,Z2000⟩,⟨(R u64 Z2848 64),Z6362,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4138 u78 78),(R (R Z7258 u44 44) u108 108),(R u12 Z522 12)⟩,⟨Z1417,(R Z5090 u78 78),Z1417,Z1417⟩,⟨Z2209,(R (R Z5706 u63 63) u127 127),Z2209,Z2209⟩,⟨Z3028,(R (R Z6574 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R Z907 u20 20),Z4426,Z7513,(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z5835 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,(R Z6774 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R Z6964 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z1145 u118 118),Z4715,(R (R Z7751 u44 44) u108 108),(R Z1145 u118 118)⟩,⟨Z1856,Z5491,Z1856,Z1856⟩,⟨Z2660,Z6134,Z2660,Z2660⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3857,(R (R Z7130 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1315,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1315,Z1315⟩,⟨Z2043,Z5612,Z2043,Z2043⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z6424 u44 44) u108 108),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4186 u63 63) u78 78) u127 127),Z7307,(R u12 Z579 12)⟩,⟨(R u84 Z1454 84),(R Z5118 u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨Z3056,(R (R Z6630 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R Z960 u20 20),Z4486,(R (R Z7571 u44 44) u108 108),(R Z960 u20 20)⟩,⟨(R u80 Z1640 80),Z5254,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2502 49),Z5863,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3378,Z6840,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R (R Z6994 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1182,(R (R Z4755 u72 72) u78 78),(R (R (R Z7798 u44 44) u108 108) u118 118),Z1182⟩,⟨(R u109 Z1917 109),Z5522,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2731 u118 118),Z6184,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z377 u16 16),(R Z3983 u72 72),Z7167,(R Z377 u16 16)⟩,⟨Z1350,(R (R Z4868 u72 72) u103 103),Z1350,Z1350⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨Z2956,(R (R Z6468 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4252 u63 63) u127 127),Z7341,(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5145 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6692,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4551 u63 63) u127 127),(R (R Z7636 u44 44) u108 108),(R u84 Z1022 84)⟩,⟨Z1735,(R Z5290 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z5958,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R Z6867 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,Z6904,(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4620 u63 63) u127 127),Z7675,Z1042⟩,⟨Z1799,Z5434,Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6048,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z3756,Z7041,Z256⟩,⟨Z1221,(R Z4802 u72 72),Z1221,Z1221⟩,⟨(R Z1975 u118 118),Z5570,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2835 u127 127),Z6264,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4036 u72 72),Z7239,(R (R Z506 u76 76) u78 78)⟩,⟨Z1402,(R Z4901 u72 72),Z1402,Z1402⟩,⟨Z2171,Z5689,Z2171,Z2171⟩,⟨Z2990,Z6538,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4362,Z7490,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5185 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R (R Z5813 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3279 64),Z6756,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R Z6927 u118 118),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z4671 u63 63) u127 127),(R (R Z7716 u44 44) u108 108),Z1118⟩,⟨Z1834,(R (R Z5463 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z6081 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3808,(R (R Z7100 u44 44) u108 108),Z300⟩,⟨Z1254,(R Z4823 u72 72),Z1254,Z1254⟩,⟨Z2031,Z5592,Z2031,Z2031⟩,⟨Z2853,Z6378,Z2853,Z2853⟩⟩,⟨⟨Z554,(R Z4151 u78 78),Z7268,Z554⟩,⟨(R u12 Z1425 12),(R Z5096 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2213 u44 44),Z5714,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3035,(R Z6582 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z922 84),Z4446,Z7525,(R u84 Z922 84)⟩,⟨(R u29 Z1565 29),Z5232,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5843,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,Z6809,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R (R Z6975 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1149,(R (R Z4720 u63 63) u127 127),(R (R Z7769 u44 44) u108 108),Z1149⟩,⟨(R Z1865 u108 108),Z5499,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2667 84),(R (R Z6144 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z354,Z3874,(R (R Z7145 u44 44) u108 108),Z354⟩,⟨Z1323,(R Z4855 u72 72),Z1323,Z1323⟩,⟨Z2047,Z5618,Z2047,Z2047⟩,⟨(R (R Z2892 u118 118) u128 128),Z6434,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4196,(R (R Z7313 u44 44) u108 108),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1469 29),(R Z5124 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),(R (R Z5746 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3063 64),(R (R Z6638 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4506,(R (R Z7590 u44 44) u108 108),(R u84 Z969 84)⟩,⟨(R Z1654 u128 128),Z5268,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2508 113),Z5869,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3393,Z6848,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7003,Z141⟩,⟨Z1195,(R (R (R Z4760 u72 72) u78 78) u103 103),(R Z7803 u118 118),Z1195⟩,⟨Z1936,Z5532,Z1936,Z1936⟩,⟨Z2749,Z6196,Z2749,Z2749⟩⟩,⟨⟨Z429,(R Z3994 u72 72),(R Z7183 u118 118),Z429⟩,⟨Z1355,(R Z4874 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R (R Z5649 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z6478,Z2965,Z2965⟩⟩,⟨⟨Z741,Z4320,Z7351,Z741⟩,⟨(R u93 Z1492 93),(R Z5150 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z5777,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6714,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1026 84),Z4577,Z7643,(R u84 Z1026 84)⟩,⟨Z1751,(R (R Z5297 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z5984,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R Z6875 u118 118),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z6889,(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),(R (R Z4588 u63 63) u127 127),Z7652,(R u84 Z1031 84)⟩,⟨Z1760,Z5310,Z1760,Z1760⟩,⟨(R u49 Z2531 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3712,Z7013,(R u84 Z177 84)⟩,⟨Z1200,(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),(R (R (R Z7823 u44 44) u108 108) u118 118),Z1200⟩,⟨Z1948,(R (R Z5541 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2756,(R (R Z6207 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z452 65),(R Z4012 u72 72),Z7216,(R u65 Z452 65)⟩,⟨Z1360,(R (R Z4881 u72 72) u103 103),Z1360,Z1360⟩,⟨Z2133,(R (R Z5662 u63 63) u127 127),Z2133,Z2133⟩,⟨Z2976,Z6496,Z2976,Z2976⟩⟩,⟨⟨Z750,Z4334,Z7362,Z750⟩,⟨(R u93 Z1497 93),(R Z5160 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3169 64),(R (R Z6724 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z6909,Z35⟩,⟨(R u93 Z1082 93),(R Z4638 u103 103),Z7697,(R u93 Z1082 93)⟩,⟨Z1815,Z5443,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6058,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3763,Z7056,Z268⟩,⟨(R u84 Z1228 84),(R Z4810 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1984,Z5579,Z1984,Z1984⟩,⟨Z2840,Z6280,Z2840,Z2840⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7245,(R (R Z511 u76 76) u78 78)⟩,⟨Z1409,(R Z5061 u78 78),Z1409,Z1409⟩,⟨Z2182,(R (R Z5697 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2995,(R Z6552 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4384,Z7502,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5190 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3284 64),Z6762,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,Z6949,(R u65 Z67 65)⟩,⟨Z1124,Z4702,(R (R Z7741 u44 44) u108 108),Z1124⟩,⟨(R Z1844 u44 44),Z5475,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2645,Z6114,Z2645,Z2645⟩⟩,⟨⟨Z321,Z3821,(R Z7113 u118 118),Z321⟩,⟨(R u93 Z1286 93),(R Z4831 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2036,Z5601,Z2036,Z2036⟩,⟨Z2859,Z6408,Z2859,Z2859⟩⟩,⟨⟨(R Z560 u76 76),(R Z4167 u78 78),(R (R Z7275 u44 44) u108 108),(R Z560 u76 76)⟩,⟨(R u84 Z1441 84),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,(R (R Z5724 u63 63) u127 127),Z2232,Z2232⟩,⟨(R Z3048 u127 127),(R (R Z6602 u44 44) u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z927,Z4458,Z7535,Z927⟩,⟨(R u93 Z1590 93),Z5244,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5850,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3352,Z6821,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z6984,(R u1 Z104 1)⟩,⟨Z1158,(R (R Z4728 u63 63) u127 127),(R (R Z7776 u44 44) u108 108),Z1158⟩,⟨(R Z1870 u108 108),Z5504,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2673 84),Z6156,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z363,Z3881,(R (R (R Z7153 u44 44) u108 108) u118 118),Z363⟩,⟨Z1336,(R (R Z4860 u72 72) u103 103),Z1336,Z1336⟩,⟨Z2068,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2068,Z2068⟩,⟨(R u113 Z2933 113),Z6454,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4219,(R (R Z7325 u44 44) u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5133 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),(R (R Z5751 u63 63) u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3082,(R Z6654 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z988,Z4516,(R (R Z7605 u44 44) u108 108),Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5279,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5886,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3403,(R Z6858 u118 118),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z6893,(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),Z4595,Z7661,(R u84 Z1035 84)⟩,⟨Z1765,Z5422,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6014,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z218,Z3719,(R (R Z7018 u44 44) u108 108),Z218⟩,⟨Z1205,(R Z4775 u72 72),Z1205,Z1205⟩,⟨Z1961,(R Z5560 u103 103),Z1961,Z1961⟩,⟨Z2787,Z6238,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4020 u72 72) u103 103),Z7229,(R u12 Z470 12)⟩,⟨Z1375,(R Z4887 u72 72),Z1375,Z1375⟩,⟨Z2156,Z5674,Z2156,Z2156⟩,⟨Z2983,(R (R Z6508 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u80 Z759 80),(R Z4340 u103 103),(R (R Z7377 u44 44) u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),(R (R Z5169 u78 78) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5798,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),Z6740,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z6913,(R u1 Z39 1)⟩,⟨Z1096,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7707 u118 118),Z1096⟩,⟨Z1821,(R (R Z5453 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6066,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3773,Z7064,Z292⟩,⟨(R u84 Z1234 84),(R Z4815 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1996,(R (R Z5583 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u64 Z2845 64),Z6354,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4130 u78 78),Z7251,(R u12 Z516 12)⟩,⟨Z1413,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z5703,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2999,Z6564,Z2999,Z2999⟩⟩,⟨⟨Z900,(R (R Z4418 u63 63) u127 127),Z7508,Z900⟩,⟨(R u93 Z1535 93),Z5213,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),(R Z5832 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3318,Z6771,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z6956,(R u65 Z71 65)⟩,⟨Z1142,Z4709,(R (R Z7748 u44 44) u108 108),Z1142⟩,⟨Z1850,(R (R Z5480 u63 63) u127 127),Z1850,Z1850⟩,⟨(R Z2653 u20 20),Z6128,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z343,Z3847,(R (R Z7121 u44 44) u108 108),Z343⟩,⟨(R u93 Z1299 93),(R Z4838 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2040,(R (R Z5607 u63 63) u127 127),Z2040,Z2040⟩,⟨Z2876,Z6416,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z567 12),(R Z4182 u78 78),Z7281,(R u12 Z567 12)⟩,⟨(R u84 Z1448 84),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2238 u108 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,Z6618,Z3052,Z3052⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4467 u63 63) u127 127),(R (R (R Z7547 u44 44) u108 108) u118 118),(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),Z5249,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2495 49),(R (R Z5859 u63 63) u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3363,(R (R Z6832 u44 44) u108 108),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z6988,(R u65 Z118 65)⟩,⟨Z1172,(R (R Z4751 u72 72) u78 78),(R (R Z7780 u44 44) u108 108),Z1172⟩,⟨(R u45 Z1880 45),(R (R Z5508 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2705,Z6172,Z2705,Z2705⟩⟩,⟨⟨Z372,(R (R Z3978 u72 72) u78 78),(R Z7158 u118 118),Z372⟩,⟨Z1347,(R Z4865 u72 72),Z1347,Z1347⟩,⟨(R (R Z2079 u72 72) u103 103),Z5636,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2946,Z6462,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,Z7337,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5141 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z5762 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3100 u128 128),(R Z6674 u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),Z4538,(R (R Z7615 u44 44) u108 108),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z5926 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,(R (R (R Z6864 u44 44) u108 108) u118 118),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z6897,(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),Z4616,(R (R (R Z7668 u44 44) u108 108) u118 118),(R u84 Z1039 84)⟩,⟨Z1788,Z5429,Z1788,Z1788⟩,⟨(R Z2574 u118 118),Z6034,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,Z7023,(R u65 Z233 65)⟩,⟨Z1215,(R Z4799 u72 72),Z1215,Z1215⟩,⟨Z1972,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1972,Z1972⟩,⟨Z2817,Z6256,Z2817,Z2817⟩⟩,⟨⟨Z478,(R Z4030 u72 72),(R Z7233 u118 118),Z478⟩,⟨Z1386,(R Z4898 u72 72),Z1386,Z1386⟩,⟨Z2161,(R Z5682 u103 103),Z2161,Z2161⟩,⟨Z2987,Z6528,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4354,(R (R Z7381 u44 44) u108 108),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1505 29),(R Z5176 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3276 64),Z6753,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,Z6922,(R u1 Z43 1)⟩,⟨Z1111,Z4667,(R (R (R Z7713 u44 44) u108 108) u118 118),Z1111⟩,⟨Z1828,Z5460,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3797,Z7086,(R (R Z297 u72 72) u78 78)⟩,⟨Z1242,(R Z4819 u72 72),Z1242,Z1242⟩,⟨Z2001,Z5587,Z2001,Z2001⟩,⟨(R u64 Z2849 64),Z6366,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z531,(R Z4140 u78 78),Z7259,Z531⟩,⟨(R u12 Z1419 12),(R Z5091 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2210 u44 44),(R (R Z5707 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3029,(R (R Z6576 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z908,Z4436,(R (R Z7515 u44 44) u108 108),Z908⟩,⟨(R u29 Z1555 29),Z5223,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3327,(R (R Z6799 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z6966 u118 118),(R u1 Z90 1)⟩,⟨(R Z1146 u118 118),Z4716,(R (R Z7752 u44 44) u108 108),(R Z1146 u118 118)⟩,⟨Z1857,Z5492,Z1857,Z1857⟩,⟨(R u84 Z2661 84),Z6136,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3861,(R Z7132 u118 118),(R (R Z350 u72 72) u103 103)⟩,⟨Z1316,(R Z4849 u72 72),Z1316,Z1316⟩,⟨Z2044,Z5613,Z2044,Z2044⟩,⟨(R Z2889 u118 118),Z6428,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4187 u63 63) u78 78) u127 127),Z7308,(R (R u12 Z586 12) u16 16)⟩,⟨(R u84 Z1457 84),(R Z5120 u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2297 45),(R (R Z5737 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3057 64),(R (R Z6632 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z962,Z4490,(R Z7573 u118 118),Z962⟩,⟨(R u80 Z1644 80),(R (R Z5257 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2505 49),(R (R Z5865 u63 63) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,(R (R Z6841 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,(R Z6996 u118 118),(R u65 Z128 65)⟩,⟨Z1184,(R (R Z4756 u72 72) u78 78),(R (R Z7799 u44 44) u108 108),Z1184⟩,⟨(R Z1920 u103 103),Z5526,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,Z6191,Z2742,Z2742⟩⟩,⟨⟨(R Z378 u16 16),(R Z3990 u72 72),Z7177,(R Z378 u16 16)⟩,⟨Z1352,(R Z4871 u72 72),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z6472,Z2958,Z2958⟩⟩,⟨⟨(R Z695 u16 16),Z4314,Z7345,(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5146 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,Z6696,Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4552 u63 63) u127 127),(R Z7638 u118 118),(R u84 Z1023 84)⟩,⟨Z1736,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1736,Z1736⟩,⟨Z2522,Z5962,Z2522,Z2522⟩,⟨Z3454,(R Z6869 u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,Z6905,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R Z4623 u103 103),(R Z7679 u118 118),(R u29 Z1044 29)⟩,⟨Z1811,Z5436,Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z6050,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,Z3758,Z7042,Z261⟩,⟨(R Z1223 u20 20),(R Z4803 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z1976 u118 118),(R (R Z5571 u63 63) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2836 u103 103),(R (R Z6266 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4038 u72 72),Z7240,(R (R Z507 u76 76) u78 78)⟩,⟨Z1405,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1405,Z1405⟩,⟨Z2172,Z5690,Z2172,Z2172⟩,⟨Z2991,(R (R Z6542 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4364,Z7491,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z5814,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3280 64),(R (R Z6757 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,Z6930,(R u65 Z63 65)⟩,⟨Z1119,(R (R Z4672 u63 63) u127 127),Z7733,Z1119⟩,⟨Z1837,Z5464,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z6082 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,Z3810,(R Z7102 u118 118),Z308⟩,⟨(R u29 Z1255 29),(R Z4824 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,Z5593,Z2032,Z2032⟩,⟨(R u64 Z2854 64),(R Z6382 u118 118),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z555,(R Z4155 u78 78),Z7269,Z555⟩,⟨Z1426,(R Z5097 u78 78),Z1426,Z1426⟩,⟨(R Z2214 u44 44),(R (R Z5716 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3041,(R Z6584 u118 118),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z923 84),Z4449,(R Z7526 u118 118),(R u84 Z923 84)⟩,⟨(R u29 Z1567 29),Z5233,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z5846 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3337,Z6810,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R Z6977 u118 118),(R u1 Z100 1)⟩,⟨Z1151,Z4722,Z7770,Z1151⟩,⟨(R Z1866 u108 108),Z5500,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2669 84),Z6146,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z356,Z3875,Z7146,Z356⟩,⟨Z1327,(R Z4856 u72 72),Z1327,Z1327⟩,⟨Z2048,(R (R Z5624 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u49 Z2895 49),Z6436,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4198,Z7314,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1470 29),(R Z5125 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z5747,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3065 64),(R (R Z6640 u44 44) u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4510 u63 63) u127 127),(R Z7592 u118 118),(R u84 Z970 84)⟩,⟨Z1659,(R Z5269 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R (R Z5870 u63 63) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R (R Z6849 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3688,(R Z7004 u118 118),(R u12 Z150 12)⟩,⟨Z1196,(R (R Z4761 u72 72) u78 78),(R (R (R Z7818 u44 44) u108 108) u118 118),Z1196⟩,⟨Z1937,Z5536,Z1937,Z1937⟩,⟨Z2750,Z6198,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),(R Z3998 u72 72),Z7206,(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R (R Z5651 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2968,Z6480,Z2968,Z2968⟩⟩,⟨⟨(R Z745 u16 16),Z4326,Z7353,(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5153 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6717,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1027 84),Z4578,Z7644,(R u84 Z1027 84)⟩,⟨Z1753,Z5299,Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z5990,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z6878,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z6890,(R u65 Z19 65)⟩,⟨(R u84 Z1032 84),(R Z4591 u103 103),(R (R Z7653 u44 44) u108 108),(R u84 Z1032 84)⟩,⟨Z1761,(R (R Z5311 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z6008,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3715,Z7014,(R u84 Z183 84)⟩,⟨Z1201,(R Z4769 u72 72),(R (R (R Z7824 u44 44) u108 108) u118 118),Z1201⟩,⟨Z1949,(R (R Z5550 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2757,(R (R Z6208 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z455,(R Z4015 u72 72),(R (R Z7220 u44 44) u108 108),Z455⟩,⟨Z1368,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1368,Z1368⟩,⟨Z2136,(R Z5664 u103 103),Z2136,Z2136⟩,⟨Z2978,Z6498,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z755 80),Z4336,(R (R Z7363 u44 44) u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1498 93),(R Z5162 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5791 u103 103),Z2329,Z2329⟩,⟨Z3183,Z6731,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R (R Z6910 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R Z4643 u103 103),(R (R Z7698 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5445,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6060,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z269,Z3764,(R (R Z7061 u44 44) u108 108),Z269⟩,⟨Z1229,(R Z4811 u72 72),Z1229,Z1229⟩,⟨Z1987,(R (R Z5580 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2841,Z6284,Z2841,Z2841⟩⟩,⟨⟨Z512,(R (R (R Z4047 u63 63) u72 72) u127 127),Z7248,Z512⟩,⟨Z1410,(R Z5064 u78 78),Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z5698,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2996,Z6554,Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4388,Z7503,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R (R (R Z5191 u63 63) u78 78) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z6766,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z6950,(R u65 Z68 65)⟩,⟨Z1132,(R (R Z4706 u63 63) u127 127),Z7742,Z1132⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨(R Z2650 u20 20),Z6118,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z323,Z3823,Z7114,Z323⟩,⟨(R u93 Z1287 93),(R Z4835 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2037,Z5602,Z2037,Z2037⟩,⟨(R u64 Z2860 64),Z6410,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4174 u78 78),(R (R Z7276 u44 44) u108 108),(R Z561 u76 76)⟩,⟨Z1443,(R Z5104 u78 78),Z1443,Z1443⟩,⟨Z2235,(R Z5726 u103 103),Z2235,Z2235⟩,⟨Z3049,(R (R Z6604 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z934,Z4462,Z7536,Z934⟩,⟨(R u93 Z1591 93),Z5245,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R (R Z5851 u63 63) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R (R Z6822 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R (R Z6985 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1160,(R (R Z4730 u63 63) u127 127),(R (R (R Z7777 u44 44) u108 108) u118 118),Z1160⟩,⟨Z1871,(R (R Z5505 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u84 Z2674 84),Z6160,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z365,Z3888,(R (R Z7154 u44 44) u108 108),Z365⟩,⟨Z1341,(R Z4861 u72 72),Z1341,Z1341⟩,⟨Z2070,Z5632,Z2070,Z2070⟩,⟨(R u113 Z2934 113),Z6456,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4223 u103 103),Z7332,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1479 29),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2312 45),(R (R Z5752 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3087,(R Z6656 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1016 84),Z4518,(R (R Z7612 u44 44) u108 108),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5281,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5890,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,Z6859,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R (R Z6894 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1036 84),Z4607,(R Z7662 u118 118),(R u84 Z1036 84)⟩,⟨Z1770,Z5425,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6016,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R (R Z7019 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1209,(R (R Z4776 u72 72) u103 103),Z1209,Z1209⟩,⟨Z1963,(R Z5562 u103 103),Z1963,Z1963⟩,⟨Z2797,Z6244,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z471 12),(R Z4022 u72 72),Z7230,(R u12 Z471 12)⟩,⟨Z1380,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z5675,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2984,Z6512,Z2984,Z2984⟩⟩,⟨⟨Z776,Z4342,(R (R (R Z7378 u44 44) u108 108) u118 118),Z776⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z5799,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z6741 u44 44) u108 108),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z6914,(R u1 Z40 1)⟩,⟨Z1101,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7708,Z1101⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6068,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3793,Z7082,(R (R Z294 u72 72) u78 78)⟩,⟨Z1236,(R Z4816 u72 72),Z1236,Z1236⟩,⟨Z1998,Z5584,Z1998,Z1998⟩,⟨Z2846,Z6356,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z518 12),(R Z4132 u78 78),(R Z7252 u118 118),(R u12 Z518 12)⟩,⟨Z1414,(R Z5088 u78 78),Z1414,Z1414⟩,⟨(R Z2188 u108 108),(R (R Z5704 u63 63) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,Z6570,Z3009,Z3009⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4419 u63 63) u127 127),Z7509,(R Z905 u20 20)⟩,⟨(R Z1552 u78 78),Z5218,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2386 45),(R Z5833 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R (R Z6772 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z6960,Z87⟩,⟨(R Z1143 u118 118),Z4710,(R (R (R Z7749 u44 44) u108 108) u118 118),(R Z1143 u118 118)⟩,⟨Z1851,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1851,Z1851⟩,⟨(R Z2654 u20 20),Z6130,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),Z3849,Z7124,(R Z347 u72 72)⟩,⟨Z1304,(R Z4839 u72 72),Z1304,Z1304⟩,⟨Z2041,(R Z5609 u103 103),Z2041,Z2041⟩,⟨Z2885,Z6420,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z568 12),(R Z4183 u78 78),(R Z7284 u118 118),(R u12 Z568 12)⟩,⟨(R u84 Z1450 84),(R Z5116 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2239 u108 108),Z5734,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3053 64),Z6620,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4468 u63 63) u127 127),Z7567,(R Z958 u20 20)⟩,⟨(R Z1627 u16 16),(R Z5250 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),(R (R Z5861 u63 63) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3368,(R Z6834 u118 118),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z6992,(R u65 Z125 65)⟩,⟨Z1177,(R (R Z4753 u72 72) u78 78),(R Z7782 u118 118),Z1177⟩,⟨(R u109 Z1905 109),Z5516,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6180,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z3979 u72 72) u78 78),Z7159,(R Z374 u16 16)⟩,⟨Z1348,(R Z4866 u72 72),Z1348,Z1348⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5637 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2949,Z6464,Z2949,Z2949⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4250 u63 63) u127 127),(R Z7338 u118 118),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5142 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R Z5763 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6676 u118 118),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1020 84),Z4546,(R (R Z7616 u44 44) u108 108),(R u84 Z1020 84)⟩,⟨Z1712,(R Z5288 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z5935 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R (R Z6865 u44 44) u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,Z6899,(R u65 Z27 65)⟩,⟨(R u84 Z1040 84),(R (R Z4618 u63 63) u127 127),(R (R Z7669 u44 44) u108 108),(R u84 Z1040 84)⟩,⟨Z1789,(R (R Z5430 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2575,Z6035,Z2575,Z2575⟩⟩,⟨⟨Z244,Z3738,(R Z7027 u118 118),Z244⟩,⟨Z1216,(R Z4800 u72 72),Z1216,Z1216⟩,⟨(R Z1973 u118 118),Z5567,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2820,Z6258,Z2820,Z2820⟩⟩,⟨⟨Z495,(R Z4034 u72 72),Z7234,Z495⟩,⟨Z1388,(R Z4899 u72 72),Z1388,Z1388⟩,⟨(R Z2162 u44 44),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2988,Z6534,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4356,Z7384,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5177 u63 63) u78 78) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z5807,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3277 64),Z6754,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R Z6925 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1114,Z4668,(R (R Z7714 u44 44) u108 108),Z1114⟩,⟨Z1830,Z5461,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6078,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3799,(R (R Z7088 u44 44) u108 108),(R Z298 u78 78)⟩,⟨(R u84 Z1245 84),(R Z4821 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2002,Z5589,Z2002,Z2002⟩,⟨(R u64 Z2851 64),Z6368,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z550,(R Z4142 u78 78),(R (R Z7265 u44 44) u108 108),Z550⟩,⟨Z1420,(R Z5092 u78 78),Z1420,Z1420⟩,⟨(R Z2211 u44 44),(R Z5709 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3033,Z6578,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z920 84),(R Z4438 u103 103),Z7522,(R u84 Z920 84)⟩,⟨(R u29 Z1556 29),Z5226,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z6802,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z6971,(R u1 Z91 1)⟩,⟨(R Z1147 u118 118),(R (R Z4718 u63 63) u127 127),(R Z7754 u118 118),(R Z1147 u118 118)⟩,⟨Z1860,(R (R Z5493 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u84 Z2663 84),Z6138,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3866,Z7137,(R (R Z351 u72 72) u103 103)⟩,⟨Z1321,(R (R Z4851 u72 72) u103 103),Z1321,Z1321⟩,⟨Z2045,Z5615,Z2045,Z2045⟩,⟨(R (R Z2890 u118 118) u128 128),(R Z6430 u118 118),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z4188 u63 63) u78 78) u127 127),Z7309,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1462 u76 76),(R Z5121 u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2298 45),Z5740,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3059 64),(R (R (R Z6634 u44 44) u108 108) u118 118),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4498,Z7576,(R u84 Z967 84)⟩,⟨(R u80 Z1646 80),Z5264,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2506 113),(R (R Z5867 u63 63) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z6843 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7001,(R u65 Z129 65)⟩,⟨Z1186,(R (R Z4757 u72 72) u78 78),(R (R Z7800 u44 44) u108 108),Z1186⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨Z2744,Z6192,Z2744,Z2744⟩⟩,⟨⟨(R Z379 u16 16),(R Z3991 u72 72),Z7180,(R Z379 u16 16)⟩,⟨Z1353,(R Z4872 u72 72),Z1353,Z1353⟩,⟨(R u45 Z2095 45),(R (R Z5646 u63 63) u127 127),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2959,(R Z6474 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z696,Z4316,(R (R Z7346 u44 44) u108 108),Z696⟩,⟨(R u93 Z1490 93),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5772,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6704,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4559 u103 103),Z7640,(R u84 Z1024 84)⟩,⟨Z1737,Z5295,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z5968,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,Z6870,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3528,Z6906,(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z4627 u103 103),Z7689,(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5438,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6052,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z262,Z3759,Z7045,Z262⟩,⟨(R Z1224 u20 20),(R Z4804 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1980,(R (R Z5576 u63 63) u127 127),Z1980,Z1980⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6268 u44 44) u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4042 u72 72),(R (R Z7241 u44 44) u108 108),(R (R Z508 u76 76) u78 78)⟩,⟨Z1406,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1406,Z1406⟩,⟨Z2179,Z5691,Z2179,Z2179⟩,⟨Z2992,(R (R Z6544 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4366 u63 63) u127 127),Z7492,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5187 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3281 64),Z6758,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z6946,(R u65 Z64 65)⟩,⟨Z1120,(R (R Z4690 u63 63) u127 127),(R (R Z7734 u44 44) u108 108),Z1120⟩,⟨(R Z1839 u44 44),(R Z5465 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),(R Z6084 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z3811,Z7107,Z309⟩,⟨(R u29 Z1266 29),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2033,Z5595,Z2033,Z2033⟩,⟨(R u64 Z2855 64),(R Z6384 u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z556,(R Z4156 u78 78),(R (R Z7272 u44 44) u108 108),Z556⟩,⟨(R u12 Z1429 12),(R Z5098 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2229,(R Z5717 u103 103),Z2229,Z2229⟩,⟨Z3045,Z6588,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z924 84),Z4451,(R (R Z7532 u44 44) u108 108),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5847,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3339,(R (R Z6811 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z6979,(R u1 Z101 1)⟩,⟨Z1152,Z4724,(R Z7771 u118 118),Z1152⟩,⟨Z1867,Z5501,Z1867,Z1867⟩,⟨(R u84 Z2670 84),Z6148,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z357,Z3877,(R Z7147 u118 118),Z357⟩,⟨Z1328,(R Z4857 u72 72),Z1328,Z1328⟩,⟨Z2049,(R Z5627 u103 103),Z2049,Z2049⟩,⟨(R u113 Z2921 113),Z6440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4202,Z7320,Z618⟩,⟨(R u29 Z1472 29),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z5748,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3067,(R (R Z6642 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4511 u63 63) u127 127),Z7597,(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5273,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z5871 u63 63) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3397,Z6853,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3707,(R (R Z7009 u44 44) u108 108),(R u12 Z156 12)⟩,⟨Z1197,(R (R Z4763 u72 72) u78 78),(R (R Z7819 u44 44) u108 108),Z1197⟩,⟨Z1940,Z5538,Z1940,Z1940⟩,⟨Z2752,Z6200,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u72 72),(R (R Z7208 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1357,(R (R Z4876 u72 72) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,Z6484,Z2970,Z2970⟩⟩,⟨⟨(R Z746 u16 16),Z4328,Z7354,(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6719,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1028 84),Z4582,(R (R Z7645 u44 44) u108 108),(R u84 Z1028 84)⟩,⟨Z1755,(R (R Z5302 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z5992,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z6884,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34852 ok34852)
