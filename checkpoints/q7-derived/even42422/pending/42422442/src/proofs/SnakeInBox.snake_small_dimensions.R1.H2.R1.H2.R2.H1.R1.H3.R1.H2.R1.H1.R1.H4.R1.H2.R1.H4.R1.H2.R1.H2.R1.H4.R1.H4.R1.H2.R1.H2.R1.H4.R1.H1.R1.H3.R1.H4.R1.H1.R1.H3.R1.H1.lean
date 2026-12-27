import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s27546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1474723) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 1062934733338279944) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288983) (lf 1153051256106614792) (lf 6510288983) (lf 6510288983)) (lf 8389566549)) (node (node (lf 1006739467) (lf 112160655638556) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 792718756635082774) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603743) (lf 7969786154746709934100) (lf 17114603743) (lf 17114603743)) (lf 9445881521099197104318)) (node (node (lf 99516339626117) (lf 963882481718313036) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681115943859833552900) (lf 1130538758212337712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1153040262869221412) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 1368227) (lf 1491028) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114897932) (lf 140751985139800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1044953867785797712) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473789))) (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1130500272888872972) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034163400) (lf 7969786150348663422988) (lf 15034163400) (lf 15034163400)) (lf 140204310323415)) (node (node (lf 10537246853) (lf 95668115193886) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558540946620442) (lf 140754333909014) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305049) (lf 9002983966861419020308) (lf 15101305049) (lf 15101305049)) (lf 3227907)) (node (node (lf 118209782210711) (lf 1080962878159061036) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 1130533261996294212) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 7969876242132420296752) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178833)) (node (node (lf 8412490009117514285188) (lf 117661435084876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130856783528078) (lf 1130538762373087342) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 9076861052532334362712) (lf 140203907735727) (lf 140203907735727)) (lf 107212853379100))) (node (node (node (lf 11074117765) (lf 918844288233209928) (lf 11074117765) (lf 11074117765)) (node (lf 1369155862660497452) (lf 1130538755796418572) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1826971) (lf 9076861010750892507148) (lf 1826971) (lf 1826971)) (lf 860249)) (node (node (lf 1171591) (lf 11544100908) (lf 1171591) (lf 1171591)) (node (lf 1548349) (lf 91269867552806) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1044917583901933590) (lf 1990887) (lf 1990887)) (lf 3244303)) (node (node (lf 729097) (lf 8265060173910305767468) (lf 729097) (lf 729097)) (node (lf 57730333745161) (lf 138004279394374) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 9076861030542101807152) (lf 16040960235) (lf 16040960235)) (lf 3473755)) (node (node (lf 8486322021408760414342) (lf 139653010145376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16309182611) (lf 7231799291609604079624) (lf 16309182611) (lf 16309182611)) (lf 62129856716849) (lf 94569275613228))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 85222083837972) (lf 12148170899) (lf 12148170899)) (node (lf 6241755165) (lf 972855590743834638) (lf 6241755165) (lf 6241755165)) (lf 139104664527069)) (node (node (lf 11879424137) (lf 112162401222732) (lf 11879424137) (lf 11879424137)) (node (lf 17114325175) (lf 1130511270421233712) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 882795691616272420) (lf 7852564549) (lf 7852564549)) (lf 3227941)) (node (node (lf 1302559) (lf 138550143057966) (lf 1302559) (lf 1302559)) (node (lf 1925323) (lf 138003205521488) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 1153049061109858372) (lf 132507057873069) (lf 132507057873069)) (lf 3244397)) (node (node (lf 1044931881915941000) (lf 747682759421771784) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 103367511432038939215151126) (lf 8560172030501967134728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507057856689) (lf 98967589773356)))) (node (node (node (node (lf 1106053) (lf 1491011) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1098963530357309448) (lf 130304812884133) (lf 130304812884133)) (node (lf 53332287332425) (lf 5534689831825006821388) (lf 53332287332425) (lf 53332287332425)) (lf 1135041812513980596)) (node (node (lf 7453250302387237781643) (lf 131951865233436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855784546461073558) (lf 137998776188950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2089183) (lf 7969876226739257507860) (lf 2089183) (lf 2089183)) (lf 141304358904033)) (node (node (lf 98966046916740) (lf 131952670539860) (lf 98966046916740) (lf 98966046916740)) (node (lf 918844288368394372) (lf 107762541969476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798663) (lf 7969876236634862157862) (lf 7986798663) (lf 7986798663)) (lf 3195205)) (node (node (lf 1315075282931302404) (lf 16912924796) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130305886822541) (lf 1071984265065775208) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1108004263508508752) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 131404458762415) (lf 137998105100300) (lf 131404458762415) (lf 131404458762415)) (node (lf 778323) (lf 1153029266142167052) (lf 778323) (lf 778323)) (lf 1144050111280365782)) (node (node (lf 13758603405) (lf 112160789856286) (lf 13758603405) (lf 13758603405)) (node (lf 1548443) (lf 90170355925028) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 738672807629848598) (lf 843877) (lf 843877)) (lf 3449251)) (node (node (lf 963870386419851410) (lf 109962706092076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 57730333745223) (lf 1130538759554515012) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388489) (lf 972874282441424944) (lf 132506789388489) (lf 132506789388489)) (lf 3375445)) (node (node (lf 1324114368627269666) (lf 139651667968076) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 9076897081329353392216) (lf 16040943791) (lf 16040943791)) (lf 1144021518205829148))) (node (node (node (lf 13221798021) (lf 1144024269602144328) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 137998239318030) (lf 11879702701) (lf 11879702701)) (node (lf 2056395) (lf 738668409583337486) (lf 2056395) (lf 2056395)) (lf 2072827)) (node (node (lf 10671480971) (lf 1080958479844114476) (lf 10671480971) (lf 10671480971)) (node (lf 12685058221) (lf 972868789379727398) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 140747555340310) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 1286299) (lf 1080958476085788716) (lf 1286299) (lf 1286299)) (node (lf 128106595131529) (lf 130850138996806) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1062957271447289924) (lf 16040943787) (lf 16040943787)) (lf 3408225)) (node (node (lf 128104447402149) (lf 8855355999663247949896) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327403610133) (lf 1153003977105915912) (lf 64327403610133) (lf 64327403610133)) (lf 62129454063665) (lf 1597608))) (node (node (node (lf 10134610055) (lf 11275567132) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 972862741596012564) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101304989) (lf 1153049057485979662) (lf 15101304989) (lf 15101304989)) (lf 9445872513899808129212)) (node (node (lf 1204243) (lf 13423149128) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 138000521101360) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 90165322760228) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 13691682892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535388921869) (lf 138004547862608) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 127550328799302) (lf 139104396091621) (lf 139104396091621)) (lf 3408241)) (node (node (lf 11611234443) (lf 882790748243132424) (lf 11611234443) (lf 11611234443)) (node (lf 135804116164759) (lf 1044909887320539144) (lf 135804116164759) (lf 135804116164759)) (lf 1153054011731837104) (lf 900814494413422636)))) (node (node (node (node (lf 1138823) (lf 139651064447102) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 140754333794312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729173) (lf 1153003977374351372) (lf 729173) (lf 729173)) (lf 138554908639412)) (node (node (lf 42333143932933) (lf 918820091528314908) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974220062870) (lf 1130531059885998102) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517712) (lf 972858889278636052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304291885280)) (node (node (lf 5838659603) (lf 810743601981407276) (lf 5838659603) (lf 5838659603)) (node (lf 12027664485213765386246) (lf 138001863278660) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 140748629000230) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 95119098552453) (lf 112163608428616) (lf 95119098552453) (lf 95119098552453)) (node (lf 1062970472097464460) (lf 140753058881640) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995246) (lf 1099008059235991632) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 711654507528044572))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (node (lf 7010555477762724118670) (lf 1044920335097200652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1827037) (lf 972854491232206860) (lf 1827037) (lf 1827037)) (lf 1144050110474928310)) (node (node (lf 7527046286980775231620) (lf 131951999451166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564827) (lf 1130531060825522212) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 747680006884605974) (lf 843811) (lf 843811)) (lf 3178761)) (node (node (lf 188437) (lf 123156845821996) (lf 188437) (lf 188437)) (node (lf 57729796874309) (lf 8255045702) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 972874282441506864) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539285)) (node (node (lf 100617059377319) (lf 16912449620) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791060552) (lf 6493920521460625080328) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 1153051262549065832) (lf 17114718383) (lf 17114718383)) (lf 13087522846))) (node (node (node (lf 1543577607) (lf 1080976073842098252) (lf 1543577607) (lf 1543577607)) (node (lf 16174686383) (lf 1071941932995690510) (lf 16174686383) (lf 16174686383)) (node (lf 6510321749) (lf 1153018271159943182) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 11745353871) (lf 1135002774884286510) (lf 11745353871) (lf 11745353871)) (node (lf 16980091053) (lf 1062940781927301158) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1153051257046138902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 1286173) (lf 963870387493060654) (lf 1286173) (lf 1286173)) (node (lf 127556839309448) (lf 138005084799046) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792478797) (lf 1062957271447371844) (lf 68726792478797) (lf 68726792478797)) (lf 3514795)) (node (node (lf 128104984289445) (lf 1144026463994544204) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762974726248130400632852) (lf 747672310303211528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13577312604388730732592) (lf 112161460944931))) (node (node (node (lf 1122313) (lf 7379472334386467536924) (lf 1122313) (lf 1122313)) (node (lf 134702859460757) (lf 1130531059751780372) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510338135) (lf 675621313334919188) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902398014)) (node (node (lf 14161191059) (lf 15033761888) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 1130531061630828592) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 972867685371740196) (lf 15906676933) (lf 15906676933)) (lf 3375405)) (node (node (lf 1843359) (lf 16107602032) (lf 1843359) (lf 1843359)) (node (lf 44535388872717) (lf 138005219033168) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1044953867785797702) (lf 139104396091565) (lf 139104396091565)) (lf 3375481)) (node (node (lf 8633859947400709554314) (lf 74775045652488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108004270019068054) (lf 1062924286098538504) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16577896691) (lf 1080958479508570156)))) (node (node (node (node (lf 1204363) (lf 13691543628) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 738675560435449868) (lf 1433647) (lf 1433647)) (node (lf 123159866687688) (lf 1153011673955860492) (lf 123159866687688) (lf 123159866687688)) (lf 7986798679)) (node (node (lf 10537246859) (lf 1134992876326518812) (lf 10537246859) (lf 10537246859)) (node (lf 516147) (lf 1130534358420930582) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 1044916484390387732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162371)) (node (node (lf 118208171532435) (lf 900818893063913516) (lf 118208171532435) (lf 118208171532435)) (node (lf 1646665) (lf 1130522266879852612) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9076861025044543668262) (lf 16577781927) (lf 16577781927)) (lf 3342663)) (node (node (lf 99517413499013) (lf 131954818023496) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040845455) (lf 1108015261108060268) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735783) (lf 8707908156658962727000) (lf 140203907735783) (lf 140203907735783)) (lf 878297595318222876))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 1071941932861472780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810587) (lf 8560262104693537964044) (lf 1810587) (lf 1810587)) (lf 974953)) (node (node (lf 10671480971) (lf 1134993975838146590) (lf 10671480971) (lf 10671480971)) (node (lf 2056371) (lf 140754334023716) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 882787995705966614) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 729111) (lf 7527172396562072010796) (lf 729111) (lf 729111)) (node (lf 57729259970569) (lf 118755510911046) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 8560262124484747264048) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539287)) (node (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 7969660047360073564168) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 9076897092324469669996) (lf 62129856946257) (lf 62129856946257)) (lf 1008893184392585246))) (node (node (node (lf 2617368583) (lf 1144031966183538774) (lf 2617368583) (lf 2617368583)) (node (lf 16174686377) (lf 738675560972320788) (lf 16174686377) (lf 16174686377)) (node (lf 6241820749) (lf 1153029266276384782) (lf 6241820749) (lf 6241820749)) (lf 14020088513050138345532)) (node (node (lf 1171593) (lf 12080971860) (lf 1171593) (lf 1171593)) (node (lf 8523341871) (lf 1130537658029604902) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 747687703466000420) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 85837127663780156267462668) (lf 11677630510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5167996939) (lf 17181139014) (lf 5167996939) (lf 5167996939)) (node (lf 68726792233005) (lf 8707836088069808390212) (lf 68726792233005) (lf 68726792233005)) (lf 3211625)) (node (node (lf 1044931881915957412) (lf 698136016694919176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48934106488855) (lf 1153018270757289992) (lf 48934106488855) (lf 48934106488855)) (lf 141303419363561) (lf 13087604820))) (node (node (node (lf 11342520453) (lf 918833290499686428) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319574676) (lf 1130534358286712852) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376054815) (lf 7969732111551181389844) (lf 6376054815) (lf 6376054815)) (lf 141304358887615)) (node (node (lf 1946329107) (lf 918844286421270600) (lf 1946329107) (lf 1946329107)) (node (lf 46734412161093) (lf 1130534360165761072) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1098968476817162276) (lf 15369543845) (lf 15369543845)) (lf 3457327)) (node (node (lf 319523) (lf 112162266316876) (lf 319523) (lf 319523)) (node (lf 100344237589254090412032012) (lf 1130533263338471512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1108015258624950342) (lf 130307497500845) (lf 130307497500845)) (lf 3375485)) (node (node (lf 59926672416781) (lf 972862740790706184) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287348821) (lf 8707836055084459556872) (lf 53332287348821) (lf 53332287348821)) (lf 16577880243) (lf 13087653934))))) (node (node (node (node (node (lf 90119) (lf 1474627) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 1130533257969762312) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510288983) (lf 1153052355618258952) (lf 6510288983) (lf 6510288983)) (lf 139104664576181)) (node (node (lf 9597722763) (lf 10469670940) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418967) (lf 1130500273559961622) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 1153018271562596372) (lf 1827031) (lf 1827031)) (lf 9408965512754617893054)) (node (node (lf 810733704834072708) (lf 1080976072030158924) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 112713432342661) (lf 140749300785200) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 9076861023945032040484) (lf 7986864231) (lf 7986864231)) (lf 3350935)) (node (node (lf 1400995) (lf 14362787926) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 140754334449752) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1062968266563715152) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506557))) (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 882790748511567884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 778333) (lf 1153018271025725452) (lf 778333) (lf 778333)) (lf 140204310323383)) (node (node (lf 11610988677) (lf 12080889886) (lf 11610988677) (lf 11610988677)) (node (lf 1564861) (lf 747687708499165220) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 1153040261795479572) (lf 17248821469) (lf 17248821469)) (lf 3326211)) (node (node (lf 118209782145159) (lf 1135006073687605292) (lf 118209782145159) (lf 118209782145159)) (node (lf 48933703852103) (lf 1071964473856475204) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 8560172052492199690288) (lf 132506789404873) (lf 132506789404873)) (lf 3211601)) (node (node (lf 8412526037914533249156) (lf 123158993305676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15973728398) (lf 1130538762775740532) (lf 15973728398) (lf 15973728398)) (node (lf 16175194287) (lf 1153051261475323992) (lf 16175194287) (lf 16175194287)) (lf 1008892084880957468))) (node (node (node (lf 13221601413) (lf 109964249694280) (lf 13221601413) (lf 13221601413)) (node (lf 167133284016174) (lf 738675560569667598) (lf 167133284016174) (lf 167133284016174)) (node (lf 1728715) (lf 1153051256375050252) (lf 1728715) (lf 1728715)) (lf 1693418338862825560)) (node (node (lf 11745353871) (lf 900814494748966956) (lf 11745353871) (lf 11745353871)) (node (lf 4094009373) (lf 137999849930790) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 140747555258390) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 1261056275651919880) (lf 8855355984270085161004) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 99135754527527676485877828) (lf 129752774836294) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 107757508804676) (lf 15906726091) (lf 15906726091)) (lf 3490139)) (node (node (lf 8486322024707295297670) (lf 138554572243056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 675614715594063880) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 62129722695761) (lf 107213927809068))) (node (node (node (lf 9597689991) (lf 7526983236581629083676) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 137998641971220) (lf 16308936883) (lf 16308936883)) (node (lf 8389369885) (lf 140747018469390) (lf 8389369885) (lf 8389369885)) (lf 9445872513900345131228)) (node (node (lf 1450125) (lf 12215189588) (lf 1450125) (lf 1450125)) (node (lf 12819226783) (lf 96767425691696) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 882795692287361060) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 10551816850382935736334) (lf 139649654702126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663115) (lf 127553751547984) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 9076861041537218084932) (lf 139104127639757) (lf 139104127639757)) (lf 3309933)) (node (node (lf 1400875) (lf 1130494775062216712) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 1153029265873731592) (lf 119311441748119) (lf 119311441748119)) (lf 141303419347121) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 1597622) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 1130537656016338952) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288981) (lf 666609716033650700) (lf 6510288981) (lf 6510288981)) (lf 138554908754100)) (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 972862741730230294) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826975) (lf 8560172037099036901396) (lf 1826975) (lf 1826975)) (lf 141304224686305)) (node (node (lf 98966516703364) (lf 138549740404820) (lf 98966516703364) (lf 98966516703364)) (node (lf 8412634141899923931268) (lf 107760394485828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1153029267886997542) (lf 7986798631) (lf 7986798631)) (lf 3227973)) (node (node (lf 10773348923200854310916) (lf 17047142526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464516) (lf 1130534363923857512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574767) (lf 140751984590928) (lf 69826572574767) (lf 69826572574767)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221903) (lf 85221547048972) (lf 131403519221903) (lf 131403519221903)) (node (lf 778315) (lf 972854491232124940) (lf 778315) (lf 778315)) (lf 1144050111280365750)) (node (node (lf 13758734477) (lf 10603888670) (lf 13758734477) (lf 13758734477)) (node (lf 2056381) (lf 137999715713060) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 1153011674626949142) (lf 827459) (lf 827459)) (lf 3482023)) (node (node (lf 963870385950048390) (lf 112161729380396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166964745) (lf 140750642962500) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388457) (lf 1044931877553094704) (lf 132506789388457) (lf 132506789388457)) (lf 3391829)) (node (node (lf 10847144907794593103878) (lf 14362001492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 5534653800828964536328) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1153055659521900632) (lf 17114718439) (lf 17114718439)) (lf 878297595452440606))) (node (node (node (lf 7231862348606289805445) (lf 112155823800387) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 137998239399950) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663131) (lf 7231916388498450808846) (lf 1663131) (lf 1663131)) (lf 2089211)) (node (node (lf 11745222795) (lf 1135001675372658732) (lf 11745222795) (lf 11745222795)) (node (lf 12685058205) (lf 1130522264866586662) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 1153040261929697302) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 1302683) (lf 1135001672419541036) (lf 1302683) (lf 1302683)) (node (lf 128107668906121) (lf 138004682096710) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 140750642266180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)) (node (node (lf 97318121824393) (lf 963882476215369804) (lf 97318121824393) (lf 97318121824393)) (node (lf 64327135043605) (lf 738665111048454152) (lf 64327135043605) (lf 64327135043605)) (lf 13577312605488510992464) (lf 109962437656611))) (node (node (node (lf 11208351879) (lf 918826693429919772) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 972858891627593748) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353229) (lf 9076861011850404134926) (lf 16980353229) (lf 16980353229)) (lf 9335178535360133824700)) (node (node (lf 1543675923) (lf 13691584588) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 972874286937866288) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 972867685371658276) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 14966579351) (lf 1474644) (lf 14966579351) (lf 14966579351)) (node (lf 59928551710789) (lf 130852286480464) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 129749620490310) (lf 132507057823949) (lf 132507057823949)) (lf 3457393)) (node (node (lf 15772000427) (lf 1130511267736879112) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568621101266) (lf 140746615734280) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153054011731804336) (lf 918828892922937388)))) (node (node (node (node (lf 1204359) (lf 13423108168) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 698139315498287116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794713) (lf 738667309400621068) (lf 794713) (lf 794713)) (lf 2023543)) (node (node (lf 42334217805837) (lf 7896125283639350624284) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 1062934734277804054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 1044916484390305812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1157564759124345056)) (node (node (lf 5838725143) (lf 95669054717996) (lf 5838725143) (lf 5838725143)) (node (lf 12027736542807803314182) (lf 972885277557686299) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 972868784883367974) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 99517145063557) (lf 13422461000) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854107422429315212) (lf 140754334580840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 1108015258624950352) (lf 140203907735787) (lf 140203907735787)) (lf 878288799225069596))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 1130531059214909452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1810643) (lf 1044912086343876620) (lf 1810643) (lf 1810643)) (lf 9372058511608756486326)) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 1062939682415673380) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 7969786155846221561878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 5972877333) (lf 131952938975276) (lf 5972877333) (lf 5972877333)) (node (lf 44535120437257) (lf 16844980294) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 1044931877553176624) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359063)) (node (node (lf 96218610196615) (lf 17046683732) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271052884082760) (lf 7231790284410349322248) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372026984762366017710) (lf 1153052362060709992) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 900827138461597726))) (node (node (node (lf 2617319431) (lf 123151745450051) (lf 2617319431) (lf 2617319431)) (node (lf 11879686313) (lf 1130534357884059662) (lf 11879686313) (lf 11879686313)) (node (lf 6510321741) (lf 882783596988366862) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347548)) (node (node (lf 9597722761) (lf 1474728) (lf 9597722761) (lf 9597722761)) (node (lf 16980091037) (lf 1130533259983028262) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 1153052356557783062) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 10478164980977407000588) (lf 1144014372588208174) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127557845983368) (lf 135250333057094) (lf 127557845983368) (lf 127557845983368)) (node (lf 68727060930637) (lf 1098986069003206724) (lf 68727060930637) (lf 68727060930637)) (lf 3162467)) (node (node (lf 128104447385737) (lf 9298122895628379537484) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400518164) (lf 7231916385199915925512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 132507192107241) (lf 112161461657676))) (node (node (node (lf 1188989884648439812) (lf 7527046286976412385308) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322458773) (lf 1062934734143586324) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523620447) (lf 7969669061156398088212) (lf 8523620447) (lf 8523620447)) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 16107503728) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 1062946279485440048) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1044925280483409956) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 1843357) (lf 16912908412) (lf 1843357) (lf 1843357)) (node (lf 59928820162573) (lf 17181139024) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 140751984590918) (lf 132507057627309) (lf 132507057627309)) (lf 3449251)) (node (node (lf 1417261) (lf 137997836664840) (lf 1417261) (lf 1417261)) (node (lf 1108007568621101206) (lf 1098953083654373384) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 16443662547) (lf 1135014320024813612)))) (node (node (node (node (lf 1335443) (lf 13690830915) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 747682759690207244) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034163414) (lf 1153012773467504652) (lf 15034163414) (lf 15034163414)) (lf 140204310421719)) (node (node (lf 11610988683) (lf 11275583518) (lf 11610988683) (lf 11610988683)) (node (lf 516139) (lf 1130537656955863062) (lf 516139) (lf 516139)) (node (lf 1585320401323098192) (lf 1107966880113098772) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3187075)) (node (node (lf 118209782145171) (lf 918833291573428268) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535120453701) (lf 1044942876092203076) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365787996326) (lf 1153051258119880742) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3424585)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (node (lf 15973728458) (lf 1130538762238869612) (lf 15973728458) (lf 15973728458)) (node (lf 16175194343) (lf 9003056061838852423768) (lf 16175194343) (lf 16175194343)) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 1130534357749841932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827027) (lf 8707836057283482812428) (lf 1827027) (lf 1827027)) (lf 974937)) (node (node (lf 11745222795) (lf 9371909846634584522782) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 792724804284579878) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 8560172038198548529174) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 172041) (lf 900814489111822380) (lf 172041) (lf 172041)) (node (lf 57730333810761) (lf 138003205521478) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992018976014504) (lf 8707836077074692112432) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359067)) (node (node (lf 100617059360903) (lf 139652339056726) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839167571) (lf 1153002877594271752) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 1153055660864077932) (lf 62129856946225) (lf 62129856946225)) (lf 1134993975838007326))) (node (node (node (lf 4764852231) (lf 1135030259721961539) (lf 4764852231) (lf 4764852231)) (node (lf 1080961229026328744) (lf 792718756500865044) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8389369941) (lf 78070694854670) (lf 8389369941) (lf 8389369941)) (lf 141304224719085)) (node (node (lf 11879440521) (lf 138550546071676) (lf 11879440521) (lf 11879440521)) (node (lf 8523341855) (lf 1130538757541249062) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 792723699068698660) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 10537312397) (lf 117659421818926) (lf 10537312397) (lf 10537312397)) (node (lf 1679563) (lf 17180876870) (lf 1679563) (lf 1679563)) (node (lf 110016382146554406048989228) (lf 8781623064364780814404) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309929)) (node (node (lf 8560081976655523119240) (lf 698139315229851656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 65426780905495) (lf 882780298453483528) (lf 65426780905495) (lf 65426780905495)) (lf 132507192074417) (lf 131954482937968))) (node (node (node (lf 13490004101) (lf 963869286773473308) (lf 13490004101) (lf 13490004101)) (node (lf 1098977826827436180) (lf 1130538756333289492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523603999) (lf 7231871355800711905300) (lf 8523603999) (lf 8523603999)) (lf 9445881521099734106334)) (node (node (lf 46731190509587) (lf 109962437754952) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926090784102505085681668) (lf 1098975076504469552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1107975676206120996) (lf 1892455) (lf 1892455)) (lf 3178801)) (node (node (lf 352291) (lf 117659824472148) (lf 352291) (lf 352291)) (node (lf 100344827885064449117683724) (lf 1130537661385048152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 140753326932038) (lf 139104127393965) (lf 139104127393965)) (lf 3391869)) (node (node (lf 59926403915789) (lf 1130522262853320712) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106603593) (lf 1153040260990173192) (lf 48934106603593) (lf 48934106603593)) (lf 9224480056519836713138) (lf 900827139535339566))))) (node (node (node (node (node (lf 548871) (lf 138550545711171) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 1071941932593037320) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401673) (lf 7969633027961332547596) (lf 5973401673) (lf 5973401673)) (lf 139104664461493)) (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 1130511268676403222) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587351) (lf 882786895523250196) (lf 17114587351) (lf 17114587351)) (lf 141304359002353)) (node (node (lf 85771907383428) (lf 1135019267558703180) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907571875973) (lf 140754334122032) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 1153051257985663012) (lf 7449927751) (lf 7449927751)) (lf 3547567)) (node (node (lf 1466531) (lf 15033876576) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1062977065811017832) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1071975465952673872) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539325))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 1130511268005314572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 761939) (lf 882782498147827724) (lf 761939) (lf 761939)) (lf 140204310192311)) (node (node (lf 13758472325) (lf 12215107614) (lf 13758472325) (lf 13758472325)) (node (lf 1548467) (lf 792723704772952100) (lf 1548467) (lf 1548467)) (node (lf 17248821465) (lf 9076861015148939018260) (lf 17248821465) (lf 17248821465)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 1144013272942362668) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729796874311) (lf 1098986071620747332) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 1153029268558086192) (lf 132506789404841) (lf 132506789404841)) (lf 3244369)) (node (node (lf 8412526040113556504708) (lf 131955086458956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130856783528078) (lf 140754334679156) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718443) (lf 9003083083436616695896) (lf 17114718443) (lf 17114718443)) (lf 1135014318951071772))) (node (node (node (lf 11074183301) (lf 963880284506996808) (lf 11074183301) (lf 11074183301)) (node (lf 167133284016172) (lf 747682759824424974) (lf 167133284016172) (lf 167133284016172)) (node (lf 2056403) (lf 7969669057857863204878) (lf 2056403) (lf 2056403)) (lf 1024123)) (node (node (lf 1302671) (lf 918828893258481708) (lf 1302671) (lf 1302671)) (node (lf 8389107757) (lf 91269867634726) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 972859988790345750) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 237595) (lf 9298077842039919706156) (lf 237595) (lf 237595)) (node (lf 128107668906181) (lf 138004547862598) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 972885277557702724) (lf 15906726059) (lf 15906726059)) (lf 3318163)) (node (node (lf 97318121824421) (lf 139654083887216) (lf 97318121824421) (lf 97318121824421)) (node (lf 64327403610181) (lf 675614716265152520) (lf 64327403610181) (lf 64327403610181)) (lf 62129722695729) (lf 1376419))) (node (node (node (lf 10134560903) (lf 711654508668895260) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 85222083919892) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 8707836058382994440206) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345131196)) (node (node (lf 1450121) (lf 117659959361622) (lf 1450121) (lf 1450121)) (node (lf 17114325167) (lf 138000521019440) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 7969876235535350530084) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 1491124) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1679437) (lf 138004279394384) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1153051260133146692) (lf 139104127639725) (lf 139104127639725)) (lf 3162479)) (node (node (lf 3154485291) (lf 792718755695558664) (lf 3154485291) (lf 3154485291)) (node (lf 122610110881943) (lf 74772159971336) (lf 122610110881943) (lf 122610110881943)) (lf 141303419314353) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 109964250497096) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 1130538755527983112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385289) (lf 7969660049559096819724) (lf 5973385289) (lf 5973385289)) (lf 134706416615604)) (node (node (lf 24740957888523) (lf 139648446742556) (lf 24740957888523) (lf 24740957888523)) (node (lf 1107989974220161174) (lf 972859991139221526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114587295) (lf 9002893894868871446548) (lf 17114587295) (lf 17114587295)) (lf 1157564759124345056)) (node (node (lf 1237015) (lf 1135039058768003184) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 138001863196740) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 91264834388006) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 1315106069256880132) (lf 1080981570527821910) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 990904631520952460) (lf 1130537662458789992) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291503) (lf 1062977062656868432) (lf 69826438291503) (lf 69826438291503)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 16107462768) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 137998105182220) (lf 131403384971431) (lf 131403384971431)) (node (lf 680011) (lf 1062926485121712140) (lf 680011) (lf 680011)) (lf 1144050111280234678)) (node (node (lf 112710479093893) (lf 117658348077086) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564851) (lf 1130522264732368932) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 7231871356900223533078) (lf 827427) (lf 827427)) (lf 3514795)) (node (node (lf 963870386419851398) (lf 11543412780) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57729259986953) (lf 140754334285892) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1062946276331012144) (lf 128108474212521) (lf 128108474212521)) (lf 3424597)) (node (node (lf 1324114368157466630) (lf 15033172052) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62128917192777) (lf 7969624018563054534664) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1153056759033544792) (lf 140203773452463) (lf 140203773452463)) (lf 10940039198))) (node (node (node (lf 1105927) (lf 112163272949836) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 1130531059349127182) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956932425629850) (lf 792711605111881742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056435)) (node (node (lf 10671480967) (lf 11678318638) (lf 10671480967) (lf 10671480967)) (node (lf 16980091061) (lf 1044926383417786406) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 1153049058022850582) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 1269907) (lf 12081020974) (lf 1269907) (lf 1269907)) (node (lf 127557845983428) (lf 134150821412934) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 972885277557784644) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 128104984289447) (lf 1080976068271833164) (lf 128104984289447) (lf 128104984289447)) (node (lf 102762974726248130400632900) (lf 7231871349203642138632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312605488510992432) (lf 109962438402120))) (node (node (node (lf 11208417415) (lf 810742501396021276) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 1130522263658627092) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832738461) (lf 1153051256509267982) (lf 14832738461) (lf 14832738461)) (lf 2089087)) (node (node (lf 10134659219) (lf 1376340) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 1130522265537675312) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1062939679261245476) (lf 15638241445) (lf 15638241445)) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 14362771542) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336231399437) (lf 138004682096720) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 130849266335814) (lf 132507057823917) (lf 132507057823917)) (lf 3482023)) (node (node (lf 11745452171) (lf 74771488530440) (lf 11745452171) (lf 11745452171)) (node (lf 999917878962176150) (lf 972852292208951304) (lf 999917878962176150) (lf 999917878962176150)) (lf 1153054011597586608) (lf 918841537910636588)))) (node (node (node (node (lf 1335431) (lf 13422362691) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 1130484879725854732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729161) (lf 738667310071709708) (lf 729161) (lf 729161)) (lf 8523800691)) (node (node (lf 9887797112474035109892) (lf 9298077833243826683932) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 516157) (lf 1130533258909286422) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 140747421040660) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304291786976)) (node (node (lf 5838659591) (lf 7527055302971760164908) (lf 5838659591) (lf 5838659591)) (node (lf 98531217821732469624815622) (lf 972885282054144068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 140748629082150) (lf 16577847527) (lf 16577847527)) (lf 3227975)) (node (node (lf 125906229469349) (lf 117661166649416) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062970472097415308) (lf 1130534364192292972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 140753326932048) (lf 16175194347) (lf 16175194347)) (lf 92369916755996))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 1062934733606715404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810635) (lf 1062926485121794060) (lf 1810635) (lf 1810635)) (lf 7986913385)) (node (node (lf 9961448981879698046982) (lf 139648580960286) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466539) (lf 1071946881670430756) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1153018271696814102) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 188425) (lf 138550008840236) (lf 188425) (lf 188425)) (node (lf 57730333745221) (lf 118753161953307) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855486620552901755048) (lf 1062946276331094064) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408215)) (node (node (lf 127005338443943) (lf 123159664394326) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271053890756680) (lf 666607516339306504) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 9076870070726705397868) (lf 1974385) (lf 1974385)) (lf 918841536971112478))) (node (node (node (lf 4764803079) (lf 138546787287107) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833321) (lf 140754333843470) (lf 132503030833321) (lf 132503030833321)) (node (lf 8389402717) (lf 882783597659455502) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347516)) (node (node (lf 1171597) (lf 109963243749448) (lf 1171597) (lf 1171597)) (node (lf 1564735) (lf 1071947981182058534) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1153055655092715542) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 10478164998020038606868) (lf 109962840309806) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1044953874296242312) (lf 135248185573446) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 140750642348100) (lf 68727060930605) (lf 68727060930605)) (lf 3195235)) (node (node (lf 128104984289417) (lf 698134917183275016) (lf 128104984289417) (lf 128104984289417)) (node (lf 1761367) (lf 792708306576998408) (lf 1761367) (lf 1761367)) (lf 141303419363565) (lf 112163273637964))) (node (node (node (lf 11342520455) (lf 95667980976156) (lf 11342520455) (lf 11342520455)) (node (lf 846776247694688404) (lf 1130533258775068692) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510338079) (lf 1153003977911222292) (lf 6510338079) (lf 6510338079)) (lf 115457101795695841518534718)) (node (node (lf 7748434236364146507923) (lf 16912810108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 1130533260654116912) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1062939679261327396) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 15033680028) (lf 17047126142) (lf 15033680028) (lf 15033680028)) (node (lf 59928551661581) (lf 17181925456) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1062977062656868422) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)) (node (node (lf 26941055082509) (lf 85221278613512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 140746615816200) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443662515) (lf 11677319203)))) (node (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 1130494775330652172) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564376776) (lf 792710504929165324) (lf 14564376776) (lf 14564376776)) (lf 140204310421687)) (node (node (lf 13758472331) (lf 94568603549726) (lf 13758472331) (lf 13758472331)) (node (lf 1007679) (lf 1130538756467507222) (lf 1007679) (lf 1007679)) (node (lf 15101321433) (lf 140747421122580) (lf 15101321433) (lf 15101321433)) (lf 3195139)) (node (node (lf 100615985488007) (lf 98967589912620) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933166964805) (lf 1130531062973005892) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 882802288686039088) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 125905692565637) (lf 139651399532616) (lf 125905692565637) (lf 125905692565637)) (node (lf 14899822734) (lf 140754334613612) (lf 14899822734) (lf 14899822734)) (node (lf 132507192058031) (lf 9076843038133824847960) (lf 132507192058031) (lf 132507192058031)) (lf 10469531676))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 1130537656284774412) (lf 1450033) (lf 1450033)) (node (lf 1827019) (lf 1153040261258608652) (lf 1827019) (lf 1827019)) (lf 958569)) (node (node (lf 1171595) (lf 783720904437121068) (lf 1171595) (lf 1171595)) (node (lf 2056363) (lf 882796796832153638) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1153029266813255702) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 5972860937) (lf 8855337969871575646252) (lf 5972860937) (lf 5972860937)) (node (lf 48933703852041) (lf 127553751547974) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 9002983982254581809200) (lf 1925227) (lf 1925227)) (lf 3391835)) (node (node (lf 127005875364007) (lf 131956428636256) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 6124994647185017716744) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 1153056760375722092) (lf 62129856913489) (lf 62129856913489)) (lf 1135014319085289502))) (node (node (node (lf 2617434119) (lf 1144052852273938499) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 882790749048438804) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 972855590743752718) (lf 6241820701) (lf 6241820701)) (lf 141304224719069)) (node (node (lf 1450127) (lf 1491112) (lf 1450127) (lf 1450127)) (node (lf 12819292335) (lf 140754334040102) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 792723699739787300) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 14832345237) (lf 123156980039726) (lf 14832345237) (lf 14832345237)) (node (lf 15772262603) (lf 17181925446) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 1153040265016705092) (lf 139104396091627) (lf 139104396091627)) (lf 3342697)) (node (node (lf 1044928033423917192) (lf 1130484879457419272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038939215151174) (lf 882780299124572168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303419363505) (lf 138551552704636))) (node (node (node (lf 13490266249) (lf 12215091228) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 747682760361295894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 747678907372978196) (lf 15101321431) (lf 15101321431)) (lf 9445881521099734106302)) (node (node (lf 5704491029) (lf 1135017068535447624) (lf 5704491029) (lf 5704491029)) (node (lf 97926681079912863791333380) (lf 1130537658700693552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 140748494864420) (lf 7449944167) (lf 7449944167)) (lf 3211569)) (node (node (lf 417827) (lf 13423263816) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 1130538760896692312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 140753461166150) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3416479)) (node (node (lf 90673421238059478307651596) (lf 1044920334828765192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973401685) (lf 1153049057083326472) (lf 5973401685) (lf 5973401685)) (lf 2007157) (lf 1135014320159031342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1491107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1130534357481406472) (lf 130304007577765) (lf 130304007577765)) (node (lf 729175) (lf 1152999579327774732) (lf 729175) (lf 729175)) (lf 138554908754148)) (node (node (lf 13624270987) (lf 123155772080156) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 85222218055702) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 882786896194338836) (lf 14967038111) (lf 14967038111)) (lf 141304359002337)) (node (node (lf 98966516703378) (lf 1144026466813460556) (lf 98966516703378) (lf 98966516703378)) (node (lf 1026932878649893058) (lf 107756837699611) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927719) (lf 882796791798988838) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 1351717) (lf 16107618416) (lf 1351717) (lf 1351717)) (node (lf 130306960629957) (lf 1130533264412213352) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 1098997064119550032) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 85221546967052) (lf 131403519221927) (lf 131403519221927)) (node (lf 761931) (lf 7969876222341210996748) (lf 761931) (lf 761931)) (lf 135805189939383)) (node (node (lf 11611119757) (lf 109961766567966) (lf 11611119757) (lf 11611119757)) (node (lf 1548459) (lf 882795697320525860) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 1153051256911921172) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3416479)) (node (node (lf 963857191810515078) (lf 12215222316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120453641) (lf 1130537660042870852) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 96762392526896) (lf 128108608430249) (lf 128108608430249)) (lf 3342673)) (node (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 140754334695542) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1153052360986968152) (lf 140203773485231) (lf 140203773485231)) (lf 1144000075715338268))) (node (node (node (lf 13221666949) (lf 1135017070347386952) (lf 13221666949) (lf 13221666949)) (node (lf 97318524526761) (lf 85221681184782) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728667) (lf 1153003977508569102) (lf 1728667) (lf 1728667)) (lf 1040507)) (node (node (lf 1433743) (lf 94569274966060) (lf 1433743) (lf 1433743)) (node (lf 8389107741) (lf 137999850012710) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 1044917583902015510) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 253979) (lf 9371864818334892130348) (lf 253979) (lf 253979)) (node (lf 119310502109321) (lf 130852286480454) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 1044942872669372484) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933972254741) (lf 7969669054559328321544) (lf 48933972254741) (lf 48933972254741)) (lf 62129722499121) (lf 1376323))) (node (node (node (lf 11208302727) (lf 98967322066972) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 137998642053140) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 1153040261392826382) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345000124)) (node (node (lf 96766553849992) (lf 131953610522736) (lf 96766553849992) (lf 96766553849992)) (node (lf 17114325151) (lf 96767425773616) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 1153029267752779812) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 13423247432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535388921925) (lf 129752774836304) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900154029) (lf 118753162035270) (lf 130307900154029) (lf 130307900154029)) (lf 3342703)) (node (node (lf 11745468587) (lf 1130500272620437512) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415255) (lf 972852292208869384) (lf 135804250415255) (lf 135804250415255)) (lf 1085498367919587504) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 117660831891542) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 140747891343368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385289) (lf 7969669056758351577100) (lf 5973385289) (lf 5973385289)) (lf 1135041812513980596)) (node (node (lf 42333143932939) (lf 7527172387765978988572) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107986125593821334) (lf 1130522263792844822) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 81369229738004) (lf 1843297) (lf 1843297)) (lf 141304291885296)) (node (node (lf 2080563219) (lf 1144046258022760560) (lf 2080563219) (lf 2080563219)) (node (lf 1026932878448541828) (lf 107762542051396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 972868784883286054) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 99517413531813) (lf 1144031965311123542) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062962225558880396) (lf 1130538761970434152) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110621361578709332567834670) (lf 140753058463824) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 16107044931) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 972862741059141644) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608356753915930) (lf 140746884169740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1112522164304265398)) (node (node (lf 112711552966797) (lf 123155906297886) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564843) (lf 1044925283906158628) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 747680006213517334) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 1543675913) (lf 117659287601196) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852101) (lf 10402529350) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789159081) (lf 140749300088880) (lf 132506789159081) (lf 132506789159081)) (lf 3473749)) (node (node (lf 10847144907794593103878) (lf 16107044948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078755400) (lf 5534689829625983565832) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 9076861061328427384936) (lf 16040911023) (lf 16040911023)) (lf 10603749406))) (node (node (node (lf 1006706695) (lf 963882483530252364) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849705) (lf 1062934733740933134) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 7969786151448175050766) (lf 1810525) (lf 1810525)) (lf 2056427)) (node (node (lf 11745222791) (lf 900815594260594734) (lf 11745222791) (lf 11745222791)) (node (lf 12684992669) (lf 1130531060959739942) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 9076861016248450646038) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 1269899) (lf 12215238702) (lf 1269899) (lf 1269899)) (node (lf 118760746287240) (lf 134148673929286) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727060930667) (lf 1044942872669454404) (lf 68727060930667) (lf 68727060930667)) (lf 3490145)) (node (node (lf 128104447402121) (lf 1135019264605585484) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762089264516544363790356) (lf 747672309632122888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13577312605488510795824) (lf 109964250382408))) (node (node (node (lf 747680011046158471) (lf 94568469331996) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 103915996881045) (lf 1044920335634071572) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353181) (lf 6493929535256949604372) (lf 16980353181) (lf 16980353181)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 14362673238) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 1044931880975925296) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 140748494782500) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 1302685) (lf 15033860192) (lf 1302685) (lf 1302685)) (node (lf 59928820162629) (lf 138005084799056) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 17180524614) (lf 139104396091597) (lf 139104396091597)) (lf 3252619)) (node (node (lf 15772016811) (lf 85221278531592) (lf 15772016811) (lf 15772016811)) (node (lf 9076798002144061571222) (lf 1044909887320621064) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1990771) (lf 94568939421740)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 698140415009931276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709622509769) (lf 7969732107153134878732) (lf 123709622509769) (lf 123709622509769)) (lf 8523800663)) (node (node (lf 9887797121270128132100) (lf 9371864809538799108124) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1007677) (lf 1071941933532561430) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 972858889278717972) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304157569248)) (node (node (lf 100615985488019) (lf 12081004588) (lf 100615985488019) (lf 100615985488019)) (node (lf 12027736550504384708614) (lf 972885279906660420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1153040263003439142) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 125905424130181) (lf 123158724870216) (lf 125905424130181) (lf 125905424130181)) (node (lf 16040681615) (lf 1130537662727225452) (lf 16040681615) (lf 16040681615)) (node (lf 132507192090799) (lf 140753461166160) (lf 132507192090799) (lf 132507192090799)) (lf 878296495806578716))) (node (node (node (lf 9463472261) (lf 16913031292) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 1130533258238197772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2056413) (lf 140746884251660) (lf 2056413) (lf 2056413)) (lf 974965)) (node (node (lf 1215997189164187654) (lf 918821191039942686) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466523) (lf 140748495478820) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 882787995034877974) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 5972877321) (lf 139649520484396) (lf 5972877321) (lf 5972877321)) (node (lf 48933166948361) (lf 118757658394694) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 140749300170800) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424599)) (node (node (lf 100616656707719) (lf 131955757547606) (lf 100616656707719) (lf 100616656707719)) (node (lf 12396716473473078755400) (lf 666607517010395144) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 1153052362329145452) (lf 62129856946281) (lf 62129856946281)) (lf 963877533244899358))) (node (node (node (lf 1543626759) (lf 138551552344148) (lf 1543626759) (lf 1543626759)) (node (lf 16174686381) (lf 1130485979774369812) (lf 16174686381) (lf 16174686381)) (node (lf 6510321693) (lf 7969876223440722624526) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675216444)) (node (node (lf 11879440525) (lf 112162267005004) (lf 11879440525) (lf 11879440525)) (node (lf 4228243487) (lf 1130534359494672422) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 1153056754604359702) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 10478164998020038606860) (lf 112161863598126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663051) (lf 138005219033158) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 8560262135479863541828) (lf 62129722466349) (lf 62129722466349)) (lf 3178857)) (node (node (lf 792726454291169416) (lf 1130480481410842632) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 65426915254343) (lf 7969786148149640167432) (lf 65426915254343) (lf 65426915254343)) (lf 132507192107185) (lf 11275624532))) (node (node (node (lf 13490004103) (lf 12080873500) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675319574692) (lf 1071941933398343700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8523604055) (lf 738671708118220820) (lf 8523604055) (lf 8523604055)) (lf 141304358953199)) (node (node (lf 1220629) (lf 17047027838) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1071953478740197424) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1071946878650286116) (lf 16443547813) (lf 16443547813)) (lf 3408175)) (node (node (lf 303139) (lf 918844287226576968) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947140) (lf 1130531064315183192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 140753058463814) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 59926672416805) (lf 137997836746760) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 8560262102494514708488) (lf 1777753) (lf 1777753)) (lf 16577880275) (lf 11678277678)))) (node (node (node (node (lf 7158066364012550996100) (lf 688195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 792718755963994124) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159866687688) (lf 792710505600253964) (lf 123159866687688) (lf 123159866687688)) (lf 135805995245751)) (node (node (lf 112710479093899) (lf 7527046288075924013086) (lf 112710479093899) (lf 112710479093899)) (node (lf 417835) (lf 140747891458070) (lf 417835) (lf 417835)) (node (lf 17248821471) (lf 8560262109091584475156) (lf 17248821471) (lf 17248821471)) (lf 3219847)) (node (node (lf 118208171532423) (lf 1008905284121002028) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 1062957274601717828) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 882802289357127728) (lf 7584161865) (lf 7584161865)) (lf 3457357)) (node (node (lf 8412526040113757855906) (lf 13690896460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15973564558) (lf 1130537662861443182) (lf 15973564558) (lf 15973564558)) (node (lf 17114734831) (lf 1153049062452035672) (lf 17114734831) (lf 17114734831)) (lf 13087506460))) (node (node (node (lf 10000375941) (lf 918844280247222307) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688749) (lf 1107970729880502284) (lf 62125695688749) (lf 62125695688749)) (node (lf 2056415) (lf 1153049057351761932) (lf 2056415) (lf 2056415)) (lf 958553)) (node (node (lf 11745222791) (lf 98967590600748) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150015983770) (lf 1130511269750145062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 82468741365782) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 729109) (lf 918828887621337132) (lf 729109) (lf 729109)) (node (lf 57729796874249) (lf 127551604064326) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1153040263674527792) (lf 7449976939) (lf 7449976939)) (lf 3440987)) (node (node (lf 8486285992611741450374) (lf 138553498501216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134419) (lf 6493929528659879837704) (lf 14430134419) (lf 14430134419)) (lf 62129856913457) (lf 1144021518340046878))) (node (node (node (lf 4764917767) (lf 1144052856904466556) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 1130511268542185492) (lf 12282405043) (lf 12282405043)) (node (lf 8389369933) (lf 140747018387470) (lf 8389369933) (lf 8389369933)) (lf 141304224653501)) (node (node (lf 1155209) (lf 109963377967176) (lf 1155209) (lf 1155209)) (node (lf 12819292319) (lf 882802294390292528) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 7969786163542802956324) (lf 7315693605) (lf 7315693605)) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 131953073193006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758980235) (lf 118757658394704) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 8707908145663846449220) (lf 132507057873101) (lf 132507057873101)) (lf 3195245)) (node (node (lf 1044931881915957384) (lf 738675560167014408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 103366625961301253300994070) (lf 7969876220142187741192) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141303419347177) (lf 139649252352126))) (node (node (node (lf 900812293645844612) (lf 109961632350236) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319459988) (lf 1130494776001740822) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843423) (lf 792714903646765076) (lf 1843423) (lf 1843423)) (lf 9445881521099733975230)) (node (node (lf 99516339626131) (lf 112161461010508) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681115941660810297348) (lf 1107982275759226928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 8707836070477622345764) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 1351843) (lf 13691699276) (lf 1351843) (lf 1351843)) (node (lf 100344827939107644646129676) (lf 140751984590875) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 140753998102598) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3441021)) (node (node (lf 130304007577771) (lf 1130531058946473992) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973401685) (lf 9076861008551869251592) (lf 5973401685) (lf 5973401685)) (lf 68727329415253) (lf 12215287971))))))
set_option maxRecDepth 524288 in
private def p27546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c1e29f855a9de33bc429c4f058986131400f4ea385d63a8c7708ebf9d7e1c5a781c4a5069d3c0628483129dff0e241854ecf9d9e1bba77ece3119ee163e2828312838733cc2c781c29df701541894ef98cb61a3a77bc4a91cc9163e6748ea90952163a77ac18103813bce27585369de3179467e4ee389d63b6276fc01901613b6e0bc80531dc51c26174802905fd070e679870903853b661788ed88e131c246744e278a1a3992384c055028233c476d80730d721c0c38c8edf00aa05046788edb00e61acc3bb87090a263b6c17584e71dda396467182fd06ca389c67d863719f233f432d8eaf9d5e15f2713cef1026a04ec6548c7707ce389a778c2871d813bbe2f8865b0c0d3bb62ef8cfc9dd713ac1864ee98d8e1b4a773c1ef057d39ae73587089dcb05e4771c50b0359070e67a8ce91d52070c6794ed9808e3b62770c1790a1a06b276fc67919b1070e76d81c319f63b762848e6483873b7466c80551db601cc35c87030ece070c760458f9db639920e1c51303020a1c1f381c1038618b40e682190cda337467e867719ee14fc2dd85050b1d3b7602a8ed19db63b440394edb804200a467182f109d63b661a2830c9daf176467e4ed5843606aa769c7171d7e06aa768c6b91d9f1c0c38c86789d9b056c01f8e489d970bac28483d7062938c61138e309d93002400981049d7b3af420d4ec799e23b1667e8ec3894a1082389cdfb0e253b0609a8ca89d7f1d143764ebd894a33f275dc5150cee3a1475cc4c70b653a96752807287cb0f941f1844c9d6f0c4c75ace530ead3a960128c7701da3a94010815b02093ace10e81aa9d6315fc757c4c70c0d3ab617484e1078a0bfa755c6b90e061c641894ea9828233c21f9c67719f90c46175831087e30fc421d83f29d4f13d472e4dcf85e2373a752c02700463052751c50907b60c5235bc7450d6d0a46032807e851f0a3c15682909d4313a429b403182ee00c213fc17904fd02d60bc821b035602d474fc6eb0d831dbc3604e9d801600240924e9b8012049a13fc50100ba06b213dc27f054a09ea74cc48307d53a5e244859f0cf5381e1728e068c2325cc1628916825b10dc21882e10cfd04a609680130251182e1ad839c8b0f184425c860a8b07161c25b85829d2b07f43c0c7810de71db43794e938a8216ca748c2dd05113a3e07681269b9712d425b85b2844b08943238dca8ebb1c0c3ae4e8d8eea1c44189418b82ee00b40fd818a8c63192c32486908c5b18b426086309d170604744c51903853a1e1788465061d3a1628a86770c553a0e17884f9061d3a063158629050e0fb273fc18303d2007a73ec6770b65399602a8e649cf7005426846798a1a0c4e1758312845308a433c85b29b5318f43208da89cf30bac03083149cef097c15f4e75808e0412739c1810a2e1342738c7530d61396e1938e5a9cdf11fc1ce4e6d80e61b7e36f8e6b8eee1aca37fc76f0dfd39a63a987569cc31dd437d4e5b9cb639840394e679ca61c82732c2eb0626398e03987111cc31dd435847878f0e1e243944e5f8c022362396c7730e5939761788347007a0c3272dc1790dce06b272cc3450a611dee28785328d4f1dec35387490929395e22a86529cab0ba417e4e538eea1c42728c43908960e32727c1770315195632286548ca719143294e4d85d2136419882fc9c97380c370403189b600c40c64e4981da0412723c48d05ce1a02722c64b090a189433f466f8c8e185c3374381858a156432c437b86f6109c1c04e4387c21aa436a466988d619a2085c6490cce19a42f884ef09a1041e083800b0215390602383088d3f001c34f869c9c7f125c3398e3d9b861d1a361c7730d8538ee17286829c7313ac1834e3789da072429a4e3589b6062a719c2e10cf938c60c08513039a06fa717c4e90a6538b613382be9c57097c1454e29808e042239bc1490e6d389e076812a8d07192c3414a5385e205fc024801e8ecb1dd43b24a5194a629442264e259c421d62711c4f900920c2a386c7450e1938863bb86de9c3f17c43174e1d81de0afa372c0ed008a09cc08446a58d4a1b92044c14f01111cde22682ab02bd1b4639b86d09c37119470cc35b0719382e70586d09c2f162411b46af8da21abc3a384969c2b192c0e185170a321a0a709c519038138460c081c29c1f079c12382369c1b034411b4e0b8f121d1a704cdf7092d381e32584890b621a02702c70b1c071dbc35e47618ede1d82700c465071937fe23382cd1bfb19243344dfb8eee1c22399c7890e6537e636387489bef37243a447378f121de2354c6a90e6d37d638687450dc519f6325867c9be71c243bb87589be315042bf4def83ce08ca6f6c5110a6114ee25a862a8a7314e425a853a8ed7126c3c146ab8d561daa6ecc2c31bb137ae6e187789bd30a4c15a823a9bcf060c0c282be9bcb079c1094dd18c8a3742363c77d0d8d378e0c782c90419378617982f50899377e1fe83bb07a137761dd83e09bb715540fe4dd988c6155432c4dd784be37560f382c9057d374e0a2846302a9374623186569b9f13d41864dcd8dba1d4e3ba86e68d371a6c3a984b29b9719cc3c686f98eda1be237ac7890de937263be877a9b8f1e243684dc58f1e1b663a886d89b871e243c346cd8592083a356c4b30eae1dd43a9449b8d5a1b3224cc49b084612626e0c54b057611326dfc3610735) (q (ReplayFast.packedGroup 6 0xc5a32cc6450cb119ce32386728db71c1436d46cf8e0a1b3a39ec7510e791c0e3a8874e8d471c0c35146b98e061ae238bc7450e2d1afe3a286be8e3f1db438f471d8eda1c7238dc7730e351a863be86a08e771e2439d47258ede1c9235dc7770d751a663ba8698885f1cfc21747418e8210ba39dc73b085d1cf63a1842e8d431cf421740078d42001a34cc699000d1a8e35180069c73196c2778eb09c6f131c2bf458f80b6163a711c0611dc1062e26f818a9c27192c74b467980c219e2334c6490cd137461788e4099fb0bc471c4cfb8a2638da07ac14d01e917ee32685fa83e3060c0f8467b8c9619ea33fc64b0cfd1a063258680837f06040df415f8292057a0d2c17f0349068e0bf81a2833f05fc0cf41a182fe0682184c2f106110c3e178830e8a97193c2a546678c92199a332c6490cc9198e324866287870bd41e1416d829605b2335c6490cd533e61638dd086170bc4185430785e20c1a67ac06d1c2514f6244853c99e30b847224ce98c96391a66ec2f11c45070e15a82af051502d60e18ce9016a016c78740b98172007a349c65f0d25085e13682be84230844153821689a715042be40b599ba33a405a84d306323b1a269c0b519d213fc3208cf11d7a3ad426980b50c7a18e42598cf919f633f46718cf49d7b3af46744ed789e23bfa6ebc2dd1bad3b1e1948ec68ddf1c0c3774ebd816a13fc175831507aa3af266eccdd01ca070a269c1c3016a134c26c8f189da70d6c1c84ed18906182a66cc51519b13b2e01e834705213ade2a08dbe9c2706041438e129d673ad42904ea588860fd2744c0dd073d2f2e1ad839a83872f2c05a81c3065a33a2730c7490e571df43954c4985d6312217fc2e905fd06b60bc81ac9c7f0b3415f41c3838633a271dc1790b1e08847694cf789fe3aaa66cc6770c51070e5e580550386336438186b91d4933ce0368181050e3a22671c4ef1ddd336638c80b5195313fc18940cb8196007a624c3d906291d9e0bc8eb28ebb1404760475589b213f42df85208dcf13fc75b469d8d721d7429045e18eba1ae229ec5b11c7512ce2e2852087e7119463b41af88e638fa05acce90dce39845e5806719b214340328ca9009a0bac6798ee10dde1c0c38c81af19e202d42888eca835f1b9c0328139195102d63738e611796019465480b519ba33cc1f98ce31dc61a7205acce90dce39845e5806719b214340bc80631892013405a831919e6075429c85b50bb6178467b8cf5044214fc77681ae87e71b9c7308bcb00ce33640328ca919d2143402682eb1dc21bbc38187191d961b9c0268ce91cc22f2c0338cd91dc21bbc38187670e32018c624821b0a1a33cc25984e719ea14f467b83f309720bac76c86288a7b14fc2dd859089671b9c7308bcb009a33a40338cd91dc21bbc38187670dd21ddc3aa80631892086c2868179002a005c17580b5063233cc298853d0bde17c467c84e1096633f42ec85df1da114f62da84d10a7a164476b4e618dce002400b8ce9016a0c6467983211dd6338a3afc7770ebd31de1ad844c8747073c03f439f873e10f41d14c1583f213741ba8f068e03398412046e799d202d418c8cf318ee33c41958bcb1de21c0466c8cf119e6143403082eb0dce144467d83d71dca1bbc3818719062d1b9e3808cd919e202d41958bcb063a338c67984eb06323374286806102f214c478e8c49043606ac37387750df6305278ec0b519e20cac06c8bca9e1b05e47864ef183aa3bc278dc03900fd3bb62c886ef0e061d9a76cc3d5062d3b2e67d83db062d30562da8cf31dda090467a81f918293b162448de098ef02d418c8ec48e0331dc3808cf098ef02d4679832b063a2f2c7798ce28e0333cc63b8f1b19f61c04274863719f131de6548cf3016a0c6409a8bcb039e3b2a380ccf30a2602d418c8537039e2f2c1908ce302763b6463b42a18f121c041504f1b816a0c641f3841c838732a409a8bca816b02d40e18cf2982b037c60a4f199cba338a76ac0e304293b4667b853f19e93b060bc8ed49d5311fc25346bd8be218a20e1cea900ca32a40e1806700ca0d2c03a86bc9d5333a45e58ec11d511c461ec87109d830134760806d1da2336278bc4e70a82174c2c04f0b89520c4a388c2eb0e213b3e1e588d88e2314343888ee09d9701fc01c869d826231da186c0611e150bf60308ecf1dc9070e09c8cf0816b070c5e580b519e50706178830c816b33a405a82fd069633c409c8ca901be305407280d919ba312434e808100b6060428981c1037e0a1c10c8cfb1e263b2a17ec07f007200dc63b8c15026232a407280d919ba312402d82fd0d3b1a7466c42fd8a260bf42698536816b073c0ea8cd9016a3372388cebf062902d605a8ca901be1c4460a40b58a1a01841758ee10dde037c06c8703182a312438c8081016a044c18a4f1586263c4e05b86c10e293c4628885329dfb110c21e83ea8e233c3c34ec50d00c205e4175821b010206ac05a86e90dde05843bb87030d3a1c6418a83d51d1e049c63b80e90056001a35eccd901ca036466e8c490436237c4678e9105ba0ad411842fd9de6338c017851305d614dc2738cf506ea0bf4383870b0eea1dbc38886bd1dfa33740fc809701023c3e06c8c489e1b06ac1218e619cc21b9a76bced719ed3bce28981cf06923bca77fc2f100863bfa785cecb1d7e3b92784c35b0741) (ReplayFast.packedGroup 6 0x13f46248bff00aa0c4c73287150042009c01487251a06358c27c8d930b7a3cf41d9424389fa3aca110cd791ec236d46bc82211a82090c7a98d1884873e7c6b18db51af214146248bff04862e6c5cc806b1eba340c7d1c0271cc93d760248f5c9f43011c6e74f9f9b6a35e42828c4917fe3df60148e649ebb07247ae47678a0e1d9a121cc6b18922ffc1218029004a358c6528ee31ef93e7627485309f3713940c6424398922ffc02782211a823e246da821f0d6a1bfc6c985c104853e266248bff1f1201ca110c2211f1335e46248bff06560c847c44dbd89ca3952110cdb51b7a073468c8c4917fe038c6208023044203746354f9589c606326decf951b793e6619083129f2f31240a08bfe9f2b0c646248bff01c631047ca8db49d8f13947634f959af23e4e28280231cc93e461ae854a9f1f097c1464f8d994a312409d8bfe9f1704ec6524f898276358c6d08ee319493e1e0218e3a8443141c02982211f0b01cc73881789dd714147324dbd9dd636f27c1c3331b253e0638b83129eff04d46674f7d828236827b8c06d1eb93dae624813517fd3d960718d409ec331245ff8ecf864e364a750c5c9064a1482624cea11892037c7b24c499d9e31247718ecb1ec13d966208d9318923b3c1a58d63071e0dc447c831b1af13d867b28cce9d433b3c0e78d191ed63a840728d4100b23d8470a4f6582623292767cdaf1d9e364a78cce551be61482779c0591e313b3e0728d41189218f46dc8ea71ac63a8419885c91d623d92750cea11b5e13fc6bc4ea19d423df468c4ea198920d2c27d8b9b1732019c77981cf1ee2358c78d8ea1194a09ec7678db89efb14346bc4f6181be3d827bdc02d03ea393a7bcc03303193dde1a5803b03a60a427b9c3d5062d3dbe396842e9ed313dc0d14ead807601fa74fc2c91bc93816055838e989338146818da11af23dbc6d7832901be31240e38d191ed603946ed8d4098933a7c7028d030076310462481a305923dca624cda11af23dbc6d7832909fe3da47028d03007613e427b8d631b7200bc75687071ca631241488cce9ee73a7c0728de51b4235e47b78daf06523da47028d03007635047ba8d191ee63daa7bac06700fd3dce10d88ce9edf35e46d08f6f0646364a7b7cf6b1b26381468181d3007613b47b48d7901ca037c7b74f7183a600ec0338f5c9edf016c6a08c410102163c6da850f0a6a16d439081c11ac53a7e7b48d791c0a340c01d8da101ca350406c80df18d6364c620805b06463a7c6d781d31edb13b40d04e9f89fe172418987210e2a358c3928e9f19b93da66bc8f6900fa01dc18c8e051a0600ec0728d4117362e641a68f5d1a32376c7b5c0d918d53da61a48f6b1b5d3d9e71087590a41381606c8d9318d638146d084131ece016c6bc4f679ece3dac7b48dae9ed719046d04f69807a38ea7b3c0e51a820c641a48d791d0236ba702cd63006a13946d080e51a82036406f8c6b1b26310419781f506e202047024f6581be31027b1c70f0d4a06327b0c08118813c3e2878f0e9ebf17246c94f5d8a2613b47adcef5037e068c6eb81a09eb30abc1094f5789f206827aac205034139a62418f08872b1404734438f871e10d41ca4f538a1a018410e8dd89ea308bc28b8e109e9f03b405c8e8e9e9b08bc6704eb19d62391a624c05f1891387e28c82871c3d3d2e1b2857c8e4300bc1b887209d7b125435087488e430ecc39187211bf6394c75e4f4989e23c4e1c4830e8b1f016c2c7821f1e253d1e12f82749e8b07bc2684f259e4a0c4a7a1c44108960e727a0c4bf0af93cfe245816c9e7b0d941874f3b89ba020401781f91c0b025c7028e549e73123c0ba4f378a1e139c2e985329e6b0dbc7264f339de20eca798c35b07153cbe17082be9e5b119c3314f2b8efa3aa2794c4f1061d39a63ae85c91cd13ace18985bd1d653c9e72986789e4b399c1d94e47805e391a791c5f119b13c8627082fe9e3f06b475f81aa816f122c16f816c800f001c05b4f1d807a13ac1854f198102385610d8e149e1f176429846bd8a221af2785c26501e91b062548e54800f1b040034eff8e2606aa6e0c1cb00ce3702778c7250e153bbe2788ed29dd7179429c4ee1891a05b276cc35f01112aae5548aab089937a616e8de89d8f0dc472a4ebd9e16395275ac37111f13ac66f98e829cd339a47414ea39d06136401987591bf60bfa74fc36507651d7602c875c9d2f14040bc4e8389b21482740c4ff0b920c4c73383b49cb719e472ccebf1c45391e1b88e4c9bb7016c6ed4dd99bb219e2722c4f10615390621d8443073938ee27581c09c6b026400f4e15816e3a7c0bc4ddb8cf2143410d8dd98e321bbc0bc4dc1844e338628b81be982b3054675831b19c93056197832319c11df6218877c8f1311fc305477d886a0e723bbc50b1cb51dd628c8e808967135425947738a0a38ea388c0610e211dbe0248e828edb060470a47518c9e37023a7c2c51bb51d162dd8c148e87018475142298bba08a239fc1771c690e0632283808cdf11dc337431589d639620aac14502a9058e0a3816282d3051c0b4418982ee06220c6c1770319055e0a2815682b305140ac4153828a054a17dc2e905f50c06174830082cf051c0b34165828e05920d5c2eb062905e60bc81aa835305e40d446758c8e19d2338c6470ce11c163228dd88caf191432b431785d6))) (q (q (ReplayFast.packedGroup 6 0x2c7c5a1850d146a05fc55981f50f8200b425e8ff706160c64732807d14013fde225843907213e0615482bb042605fc5598a3503ea112c21c82f707263fdc3f54b8585520aec1098ff3146a112c21c82f107262c7c5c28ff915652e165688b430a1a0bc458f802f097606847c08b8503a628047fdc3211cc93e065688b4300c214341788b1f063e13647c0850d0eb63a845b34ff38896053421c814f0302007c17884bb07263fcc51a8b1f168600bc7fd8ab30342071c0e48a01170a0ce47fec4ff1cc93fee1788b1f1ff307d43f68ff786e22d9a7fac05500e53fce21c844b05e20e4c7f9843908960bc41c981f70fda3fd4511836f145528be0a08a2e9feb0bc47fa4ff389760bc47f981f90fda3fd61ba8373161d3fce0a68149143206840e389d5027604145094ff183ee28627f7c03b008a275409d8a129fdb044c0b24feb8126055a0cbc52f03b605fc00f819709a1157e2af856b09a13fa6327854708993f9e08c811f003d10b6139842c9fcb07b411b4fe385e20bcc1c54fe18ad215742684fdf8c0618142684fdd88e211cc4dd4fdb898212d43064fd9815a057a7e8c1691c17382c24a424f849e3f427ebcdc31b8e0b6c7d981690b1202cc1d24ea589063a941d24fd588e611d445a4fd39a9e2fbc1908d689fa306c411a4fcf81820e7a7cdc2d30ccd35e62378f9a885b13dc0d24367885a0d9c1e742398b6208d611c82af04690e062298d7907013f362b7838a9f9706c41474fc98b423f127e3c4ed03493f1617286809f870efc07a4fc18b163ece16d847b0ce53ebe27981a09d73130475c4fab88be196270bc0b31c2d3ea60d882329f47079411f81fc9f370b4c6fe4f9788be0e027c6c5a3018e0e827c5c0f7079d0f861dd83fd07c110a621483d09f1304341f04f8386c602f40444f7f83763a422b0c56d0ac2134271fc4771c7d32963c28ca49e43119c16884810d0e0b846fe867f0d0215947904eab85a23aaa7b0c0a31ec13dc60f38249018e16c417282369ed7144c2984f658b1619ca7b0c09b003d3d46129818f03ad3d3612f82789e7b13c40e04f2588ce199a755c4671d553c8628a810a9e3f370c3394ecf8d9e1cc2755c68b1b2538fe30b86709b73063c13b4d938ae237f26bcc7830e0612426b1c5730156084a68cc2db0ce2340e6e28168995f0ad4107415981160562215c45b0c02195a1bec42b06f932963008cf88e7b1cf43c74c49841a07ac2be4bcf808e39125e1c10d0c260a325dec1b10461067e276819e80bb312402e806100be2ef202ecc49179e01745e14c4980a2014c02a8cae988313947bd4bff89da00ec0d042219b7231046248bff0442008401380291a06358c27681c0844308846bc8c4917fe364c1938ca500e508866bc8c4917fe364c1938ca51882088435986b11c42394c33c83131a3212a40e48d03004e06326dccc411b720d147d441798a1a05e26edc60d0c0e097c71f4db998922ffc6b180291882088418c8ca51af201cc73286b3095214347108d19039206346814daf9cda3dea652cc491f562ffa620cc4917fe3eac6bc8c4917fe3aac01080291ac6009465280231882376c68184f91b5e18f46dc4eab98922ffc6d7832d09fe3aac79e4eb39f5e0afa718c06b1ea1376e6248bff1b5e35e419684ff1f4536860138e6d1f75350628785d90a6508866248bff04423b3c6bc4221844235e2667c3cb1e412e661ea8f1e844308845cc8c6b1cb63462635c06b1e992e666678d4118922ffc635804f1732358c01480730d661aec7c6815102b63104040809506e2364a667cd4118922ffc635804f1732358c01480730d6638847c68ccf008a3e6c6814ccf98922ffc7c681351c92333a6a0cb991ac631247c18bfe97333e346248bff18d6013c7cb8da11dc636bc5cc8d03004e3ed47b04b99973234647c680471a82310463584f9038235e418c8ddb1ec936e67598db89a8335046d78f8d008e38c46e78db909ae31245ff8c6b0046013c0e084f91a063c943598f619ec201ca792cc4917fe008c7d94e31973234646248bff1a8236bc2808c6b06323eb43588753009e06b26a0cc4917fe008c7c68b991a323b8c6d08d790a1a0cac7324b9b808206825cccc4917fe3dfc6248bff1c6235045cc8d03004e3c946d78c6b009e3e243598e21028204ec6d08ca51dc6358c76684e51ef631025cccc4917fe3c946d78b9b173207247b58f71008a3e2a7dfc1bf1bae3bd27bec04509ee09cc0d14f259e4a35e27afc04306113c967188d4118d63df46b18f5f1e493df627f8c4917fe0cb47be4f2598922ffc027869d1a0613fc196876f06ca3c946c94fbd89ea0c3a7ddc4db1ef53ee637f82408d3b13fc196802709b61a727dbc1f1057d3ebe2a481f09c6308847d78daf1c6201b47b5cf6b199d3ebe6358c4917fe3ebc7b08c4917fe013c7db8d03004e01ca7dbc221044e145c6248bff038a06fc0368f7e9f5f31245ff8c6b009e1ac47298fae9f6b136c01386b31f6738840c64fb1898e12dc3064faf9af20cb46544f6789b613f42df8f671ef53eb6011804f00e53eae02a8d789f533e5c6d04fa789f201240e04fa5804601ca7cfc75b0d6e01ca6dac02309fa16f434ec69d00e508861108daf18922ffc6da8f61867e364a7aec3651ca93cf6624807317fd36d66da8d789d6709cc18780ab034936d66da82211b5e) (ReplayFast.packedGroup 6 0x163607c82a90576084c0cb858d011e227c35d491b8102025a44fc9f903f20aa415d8213089610e41c889f50b8e0dcc4a1891b113e0bdc4a08354913f052443989e9008e227c4ed491b92720c8c4f740f985520aec10981970b1a023c35d81f90042112c21c891b072227d42e38373128603e449089e9123a24e44f7832513fa25062ec8a0e923b137c1a289fd13de13fc7508e25031503e60fc83730b8e137448e831901f1247649c831b13dd246e35d844b087200f41c9803d03f22d0c2f74915829221cc44fc0fd127d17be01c803b05520adc2f746bb88960aa421c82b713aa00f401d8039072629445a185ef84ea246a07ccf331ca9023e0478a27011e065c07c8327145503e6010805500e61acc6fd8e210bde286426f80f88bdf00840a6814f14a6288c26e8b431ca903e65288e4f1431023e07c891d01f2112c21c8391011e065c15482bb04262cbc0fc80710d7624e42f783508d770cfc59e45ef808e0524439893f062b03f453040f9889610e41c8808f03f201c42c6819705520aec1098149029603e4439889f01ce02cc18a85c7064e250c49c85ed06a6129449f83f71282117423a8fd105ae0b6c48a85a1128d0c5602a8071029a053c5b185c50d3a0cb405a893914a60d4207cc05506e62d0c5b180490b8a1a7405a408f83f216340cb802105520aec109844b029210e415b85ef030e05dc26f8f7b0dba1aec1c8831505d601546d78321064e2c3c023827d14ca21b448d808f01f21a6218ac6bb0a1e00844a283150bb22d624a2c4df1ef61b8470181f91b5e000c04b891d86e62cba18ac439055219ac26f8f7b0dc61c340fc80210576084c5a6891d089610e418a839316120dd41808601128924765a6818705520adc59b83371612011c13e8a610792247235dc4df1ef61b8470181f900421aec04b80031b5e0c642748f0f16e60c9c5ac46bb89be00841b98b430d760c646d78055165d1aee1b28cfc8bdf07e40cb82a90576084c225814d0872053c2f786bb1486294c02281930726246c1ba8e8c948701c40eb48bd9cd601ca35dc1f90b1a0aa415d82130d762adc2ec88c90b8e02d235dc58d05520aec109844b029a10e40a78a5309da0e4c0fc88bc8bdf07e42c6819705520aec109844b029a10e40a785ef0d76294c2768393117b23146a0837516551aee63586ba8bdf065c0e485ef0d6a1c9405a8aa90b8e0dcc19383b28d77290c04081f9004217bc35986bb012e0dd445e4a5986ea3cea3b1c7630e1a39522c6c2bb05621634063823692432484024803d13bd24864f4803b154d244609d8a60917b2a9c023813b14b116365c28b6b0b1a277c15482bb0426065c53b85bb14a217bc35a86ff04891f8623a8fd08bdf008422584410872111c2f7807300aa2aaa2f7c13b14b2011c55383211551163626f858d16d60aa415d8213032e2e1453b85bb0a7e29440c586e10ec2156c1b989f50b1a0aa415d8213032e2e1453b853f14a216ec26f818b0dc21d842ad83731686065c023813b14c916365b582a90576084c0cb8b8514ee16ec52884390882112c2238751004228644ea84df1c9e1b743a988bd0b1a286c02987668b1b14fc2dd8a1909be00847278e210eb21b740bb800d001e0aa415b8ff11462144c708858d14460ba43f0869b0bde1344274852b04ee24823f0c505144d163650c8177001a003c15482b7008e13ac13a84d10bde1f84488869b0a06163451f861d12493fc627e8521065a289a45ec2a90576084c45e88c91fe6286a5b5c2a90576084c0cb8b8514ee29445b58a1909be00f42dd853f00423fc47274b6b8872112c0cb803d07260aa415d8213170a29dc2dd853f14a22dac26f818b1fe31b843b08b430ab52dae01e8aa706ea01e44624a7794a22ad426f8a3903161b8c3868b6b007a011c502813b14ed2dae51c80210896052421c839316460dd44398e5506022dac502803901fa29da5b5c33316d52e160cb82a90576084c225814d0872053c5298393170a2c8c51c837503f223140c9891a9fdf144c0df4b858872112c0a7814d14a60e4c0cb803b00420aa415d8213170a3fbc2dd81f91fe20dd426e8745122a250c3b1821d0e1a39547f989e106662b127f9c1bf0a26179a7f8c1f913d222f455e81bf0a262c2458d8055065a13546da8b0e917b087445e4b85808a00ec0a7814d14a6064c7f78b8513d23a3609d8a5c970b07e41ba891a95a3112c220839a94a329447f88a3494a307d40fc8ab28d731ae410f821b15a91ae622584410872111c522821d14a1065e15482bb0426112c21c819715e6287c35c8391154a07ec3f6837315cd1ae650f8af305520aec109844b029a10e40a7817f14a60c2c00f839315be0dd426e802f15c62b444208e5500fa1c3c4f286b91fe92b4618f832115de074c4f2430b829a053c5c2419795a20aa415d82131fe6112c21c8391029a053c0cb81f90fda2d0c1b982f114a62b14597801f016a143403084bd03160c2c36e83191d19065e0a6814f1456171c7fb8a1903ee1fb45a182f1003e133c25e84c509961f043f8830b00fa065a7fbca27145605340a7817f14a6007c5118b4306361f54428884100fa14bc1a84f819ce201ca5c2c1a102fe12ec00f47ed829a053c3f587ed003d2d0e5a1837306de288a5a1ca2b06ea2c3a568c2a90576084c7f9814d029e2b445c2801f1f02)) (q (ReplayFast.packedGroup 6 0x294c1c68b091e2e0ba472a8b47095a13843b38b4d158224840e48a6110d6023407d430b806213f418582fa8d3f00c40fa81f309fa0bec7d2830b80aa014c5608aa903920c2c022891085f7112c0a681490872053c51889fd16c62cf4011832705d60154532893903ea2abc0bf8a53071a0d4458d888f107e2104046801f008a29bc07d86b300e503ee6fd869f01f60bea49cca3113fa2d8c59e8a65064e112c0a68439029e29cc557817f14a60e341a889391082007c0cc897694e70154193802314a1299602a8327004605340a783711636294c5578a519dee36ba4e4c333139129160e48532948704d450b4a0588f634624f2c0731ce21d9a4e4cc411bea3b1a4a3c13b14dd251650d8ad51582163c5224943804600a451149419c96025a49ec02700462862490c045085921ce18c887306421f3459e487386322c6c3e6c50f0a6113f627e87cd13ea0c944f747cd8f9a13f23f8c7f106720cfc58747f193ea0cc44f447cd867e0cb459744fd806213f43f88a2b0b921f323f8c03109fa190428e814d029e008c3f88a5310e60d442e48b5f165e2dcc27f8055094a01cc3588e53078e0f5420f47f1806213f43f8851d0896110421c8447155636847b38053009e2d1c5608a4703c231aa48ecb090d3a2a9a439c0230a3a112c0a68439029e294c1c6835110e6227e7fe8b0890e7008c44f8b2f09fe0154439489f82fe05340a78371108223e400f819312ed1f360a6814f144e1f3427f805514a6288c01488739f3e3a0a3f8c0231ff91f3650c8a270d3b015434e44fd8fe2281427e80310b7e1f344f489d51d6227d22c7c0810b1d1fc60018a0f0baa1f344f489d50a3a00c4225843913ea0e342e4837106a227223e9c05b1e291f364ea803100060aec0a682a9029e294c10689df03ea3d9c50285410f9a175450747cd89e20bc40a6814f0b0227d42e4893d0fe21e56181801e878f01540d543018a8239ca07ccb5316b2338c5a6403181f22bbc32080f915de0c0401883c713ca0cfc57343c7807a2b7c1988ae6806303e457783010e42008450f8031007a00ec56f8aa515ce3d8c723403181f22bbc1808021143e27941e3803100e51c8626c84db15be012455246bb83320832018c6b31c4237ec0188adf1c8e2b9a018c049008e2a940188a5a878f0154571430186022baa1c9c14d02920412180c00301f22bbc0a7814d0602007c25e84cb05520aec0bf820d03022aec2808393078e0c640e043c795de05fc55281811576287c01683c713ca014c7da8072878f05fc0c0834703b21f321c9cae7143e112c21c8adf071a0cc475885b50b010c0657380f915de287c001844b08720bc425d84c915be0e340cb85b50afa2c0c32d863d15f5065e723870b0e4a0dc419883b281f3287c001844b029a10e40a784e706020f1c07c801f05e22b7c5718ae7071a0dc418d8841032e2bac1a589e500aa1aec29783928d77132427382bb0552160410682f115be2b8c18d85330392396c55d419785e22b7c26484e71606177c2be865b15f60f1442640f9832e2bac15482bb02fe083426583010006139c22584390d760e3407c85808d770d140e04197943e05fc552802d05520aec10684cb0602000c27381970e420c6429785811ca20d2457189e500aa1aec35880728e4305fc15482bb041a132c27380f90b020704728419795c6065c1918ae6832f065c4f28a1f02fe0aa415d820d0896052421c87c10f2a1f340498349071a1f4a35dc181157617be3a98e22832f287c0bf8aa5005a060455d8301078e000c0298197063201cc3588e530cf22b8a1e3c14d029e3c121c9c7210b6a14ca180c393060227940a08aea86030c0456f839315d600e452d83c7143e2b9c728837100f223fa1c9c30115be008450f839309f62b8c7fd89e506962b9c7288371063601e447c439386022b7c0018a1f05760aa41c98039008a279410685ef0d762bda2f7c4e7089610e42e98541071a16021c9c30115be000c2738a1f0726174c2a085ef06962b9c728804b06e216040cc819111ad0e4e1808adf143e2bdc1c9803b13ca1aee57383331f262b8a1c9c3010006139c025834b0a6203e400143018006139c01e804706020d141c980f90a6117be27385d30a610e4e52d89e509f6144c55d8ae300a604bc540839307aa388c2c6c6ed0e2e0c5a1c9c14d0296049a0cbc4e70a6a03e62ef8b02811f144c29b4003832e023c5798a1f01f22b7c1808049154a07ec01e89e50042062c37086e31c061adc1c98aef15ce0dcc19f8097000601ca1c9c345089610e41c88cfc8603011c52d803d0726279207cc08f143e2bcc0cb80f903f60c045524393827a2baa07cc08f032e03e4180c03b008a279409d8a5a81f310e422582f70726023c50f8af306ea13740cb802105520aec10980f913ca2a941ba84dd03161b8c3868e5506662b9a07ccaa5004200e452d81491c9e1b8c38688730601023e047819701f2280401d82a90576084c2c68b1f146a29445b3843908960e4c1b885ee81f3023c0cb858d163e008451a86bb1566011407c46bb98821b8c38686bb1d8e2d9a35dc33316cd163601e8047140203e609d8a72811f065c15482bb0426023c07c858d00f610e401e803908960e4c35d81f9113e0dd449c893f123a29a41978a64923b0524439c0fd10e5227e01e81f9162a2d0c49c840f127d) (ReplayFast.packedGroup 6 0x86038800304fe008418c8ed70fe2008413f800306323b5c58d833316c50086010827f085a2c6c01480030292053c59e805501b62abc105804101620d9418a40db80aa036c01f894681b710b458d84e5005205240a7807301b61acc0f98dfb1eba02c2216c003009f13c40218f12804309fc0018ad10a821adc02780210052009c01287210b92111c1c4891d14ba082c216863d1649111e0a4814f088d1c860018149029e1d0c223c0b104163ca4553404f809e3ff4597404f8e42111c359807300aa013c06a8a46888f000c2258149088210e4223814f1bf63884488889f1c9a0d9405881f304161cfc7fe8aaa92233d240014721808200fc02187210d6601cc02a89108e4338843908aa70eb7136c0c647219c4213647fe818d15511ade0018149029e2b8c02a84ff072601cc35986b71bf638843ad8977139202c4021803f0e422b7c52d8521199e16d457d8e39122927261b2838915ce393456f4977800607cc105873f15490e4e0a4814f07251d0e1c48b0e87270084014802715be2a941c4820b016109fe0188f4300d609fc4bb839314362b047c98ad4872700c47a1806b04fe25dc1c9806913b61404018804d00e61ac43a98e970e8608747328ae28e8700c403483b3826a2a5a1c9c031009a2bbc5188acd1712008c4f2427f80623d0c035897704fe2cf45188acd0046389a13fc97700620134004827f0dda1adc0398023004a0e4c509427f9e8627244bb89e100061504018806900d6013400a8017055210e413f84ff1cca0c4c4a180230e2a13c450f8a2b0e861c942e4851513aa042c7a583b284ff3d0c018806900d62b0413f8a8693c302fc01847439462285c50d8a3f065a1d0a4e4c0311e8601a44e489db8046290a4e4c0311e8601ac00185d516b2276c4e48e271599277e22082b1056e111c2fd865b0cfd276e27f832d1cc9276626c8e5493ab150433b85d50b6525de4bb832d13930c9c5b14977967a0cfc59749459c12196249ec9451575248602089209277144c299493980921f0a490c4f30416068248ac2a90872160c2c084ef0ccd231e0318f42911f037c01847c3840e3eba3cac0390209025604a8e030d69036e27280351cda393a001c44b08820e7400180d51469000e06d8a010f2a293c045800300d21f0a001c0dd0005036e3ca8a4f0116036a439c3311d6121c63a981ac908311ec0b440db80c6036c001483f9de239523f7c4d50a411fb623182c70cb11fa61928e808f9b0c9c7c947c3826a2a4a3e0c0310f2a03044ec4701843a1c043b3479581663d0a388c36d0e751b0627385348d3f0cac38844fd8a023bca256c0591c290bee46182f9118d061e7dd8fb90dc103ee0a6814f05e200f400f40318062112c220808d81b20e72018c08d13ea2cbc02a8187006228ac27e82fb089611041cd839d01f6389c56284ad14a202d207dc03109fa0bec001831901f10236001803109fa0bec273844b057605341548441029e02341b280fb030e0e6c1ce85d31e2e08345298873095a1a7c1b88b091c4e2af234fca271c4e286a0c3c14d029e24f4529894281f702341b2803109fa0bec001844b057605341548441029e27541b889e914a6083407d408d800600c427e82fb09ce112c0a684410872053c04689d513de061c4ef8a53071a27a4017831b15a215042e9857d073a283c32d8a0909c239543838e530cf22784256c1c918d50f2606380e6830f0aa415d8187041a0234018800309fa0bec0a681490792276c5688f171cea39421e4c44b08820e6c15482bb030e08344ea803103ea000c27e82fb09ce05340a785410ba6143c78b857f1ca220fc17884ad068a0c0c4fc801f0fde0f24507865b141112b60eb853481f3139c256408d800600c427e82fb09ce023418c832701f22d1c256c5d30f9903e622584410b120e6a046c03109fa0bec0468a2700aa05340a780f91432294c4a18a23062b01cc3598dfb1dee395207cc0550006139c01882bb0552061c013820d00e61acc35886b51bf6394c3928dbd14460c2c51c85d31e2e20fc33c8a1a811b00c427e82fb0006112c15d82a90872008c07c818713920834046838d16123c5c7c98b22811b023401880f905520aec0c3820d095a0c543f68047122a1a7c530431585e20aa415d8187041a00c400184fd05f6139c0a6814f062a007c0c084cb0fd214bc2bf869f00462b045ac80530cb636bc2718b4c862b0aa415d8187041a00c40a48047060621c449d83150d3f008c02a8a50895b05340a787c1118a1f0c46187951ca103e601884fd05f6000c22582bb0552110421c844701f2083455580550046139c7c98073156a1ac42e98f171ca6210207cc08d004600c400184fd05f6112c0a68439029e294c1c684ad16121a7c0e48ac100a601cc35986b11bf61d4c72a8ee509c203e234fc14f029a05fc46287d5003e066446b44ad804601547318055029e05345298023006213f417d80730d6637ec34f81c909591a7e073844b088219e418984a9073639546358abc895b19e418986c115790c2e2e083b2811b1a7c3588e530ea61acc01881f503e6008c00184fd05f6139c185808d1f2612b455a85d31e2e2106728883f0cf22a8a41fc2f10a1e05340a78181003e0c0c29844ad83e6112c0a684410872053c529838d01f73c5c1cd408d9bf607d40f9844b029a052421c814f1552)))) (q (q (ReplayFast.packedGroup 6 0x1cb421486729def01c40a14eef8a3e1742652c0fd19493b8e224808706c23eda2afc3a10b3613442af84f507153b861dd89c988f22722745c5a51d153b1e22e80fd02a93b0615a826b041d3ac6324889f19d2123428a8b889d5f03f46ef4ea1821a27a26e2c2c90332371274bc00f003a0412748c5170b653a3624486810cfe16945524e8b8b563f7a740c2c90c0a15dc3324b638c2604345b14e7b88b6194a738c5891f65374e1638dd29cdb17f413b4e638a9a194a57bc56115ee1342728c3bb13912d7e16d847b16be3eca721c31f17c936e616d8db89c73097c1444aeb858e2baa3c2c2c708c61e12713c133177538962ec839e9c1f0b247074e1f80ca049270bc4830735385615a820c95cf120c5734e0f833613a413b4e098b120e7a6fac5110c5532961638dd30d9e32926f7c2d91c7d377613482be9bb3332c09a8bfa99c7338c032812a9b8b00dc1064dbd8c2619d26dcc1e7046237bc0598589108237147d94db585ee0f3a6d4c2e31ba929862b68a60995f120c1708625195d36861708b6a9ac7117c1b986589a8302bc68cc46d1da533ce72083ec95d7374c67c80f715d5089e113828a8edb1234173876c99c709840768274999f18943414caf8b3e1a0a620c5890ce929de1648a7704e92ffe0c7825504212f0e2b9821095cf2b9c1f64bbd8c263e2232ec65d1bc23f7a5c4cde102152c56309853c8edb1db458a8aa8970b184c7094b6b8b3e2cf25b3c4891e1119a62b7866896c727f45afcdc502cd2d664fe8bc302cd2bce0c28af296a716846744b4d837a37ba5a3cfb31c2e21025a1c64f03d60afa577c0af15dd2cf62448680819b17f452340b9819a02e2065c0cf01952cde0a682611ba92cbe0808fd88de71bcc3654b258c0e09e2591c0ff0202007a58fc2b504652c6e1e1844c8edb33cc3b6806b0d712c56718876d00da05b2587c2e1091219fa584c2b5054e0aec56f4b03856a0a9c13b4aff85e60e9257dc2630bf508ee13b8279008a0682068c1e701a227a47078cf504752bde1b0854a95e7098400f4aef88da057a575c5fd04f92a963118aa495cf110c1cd435d86ba0d7c0f84ae385ca192c311861d15bf379c7a282be95ab056c1084ad184c60afa566c2f106992b2653b827c958b0afc6f381eb09a12b06179839a957b01b43b64abb8336084255bcde11cfd2ad600c812a956717dc2684aaf810a07c2555c19904212aa624682e70d052a9e2d684d0954b18742684aa385be0afa54bc255031e1fec13a4a9380823d52543c47902cd2a062a98faa94fb16241114a77856a0852539c5950b361342537c18f03c1299624183a094c30b24125819b03ce083a2cbc5970b3a13424a3c33f1b6906be32381ae8fdf11fc4a342ff863e0bfa225c3250895109e28087ee86cf109c1b34243864a090a52ec4ff1d410e56198839494b70b647b249e586b62792488c4711221294e02a8f9894a311e47f64a4f84ae358a523c2c91b71290e0168ec6947f01647604a39858628024fec47b13f928d623f8f08946311fc4ea47c1858e1f02517c4651da528ae1f38e1e944f18e46d449e9891627a2511c4f50d6d287e0248f56943711bc7cd4a1983a62ffa50bc3491e39284e16d8dc71b8611ec4fe81670c2604341f74a0988a60eac24b4a0188c23faa4fec2db0ce127e622d80fd058e05524fac1b11d2127be24082e10cfd27a617180d102d92796777838c93c303141cf49df859205240538dd7086e057a4edc47108ae125205bc121016d275623284a69393390c0b34977855e0a8c129820e928f0e8421a84a6928711e40898166927b0d6c235857b0721247624a89159c7a19c2488c3f91bb9231e16e8bbc913f1234173867e911f167c67447fb856a0a940c7820e8fe30b240c78caf1b711f0623181568f0b055c36787850cb11dce0358e8a8e87011c79e473f8af619a2357c6af02d11c862a685e88d730b9c770438787060e1c22642ff89fe00a426c8411080e3bfc17f46b7808e0c3a35ac5110a6d1ace2778eae8897018412144479bf627621d9c7fb0b6221221c9c21d0351000e1c980030e861f021c9c8c7111d05e600480370061053e030814e81f301843b9404d81be075a010c03509ca393a001c0030042013418c80f8809b1d0c1c9817900622cbc223804d002a005c001802109ce289c01180730d621d4c7a1806b15821d9c5a385410ba6143c2be83b309a1111e1b28031009a05e41c980210006289c01180730d621ad43a98725088e143c7a1806b15822d6435b8ee516a5111e1858b4682f300840bc8023004a1d0c4a18a131dc628ba0bcc74302f109fe00b8e7a82f3000c01084e70062005c00a81790a82174c28784d104fe0ece2238541055210e44ef8677021509fe01880030042112c0bc8f4300d201ac27385410ba6015403986b11ca615f402a8e270622394453e83d9068a2b220bcc05500e61ac43a98031072609fc0bc806d1cca14141d9444b8042000c07cc0f915a105e649e86b902f109fe018806b1c4e09fa223c44b08821acc2d943938042000c571844707261fc457b874300621c8439f47f180060e4c57184471dd50e4e0118393143d1d0e225844101aa0e7239fcedd15fd1c862878b030d6f112c22089d50d67033c1ce4447864e2b9a216c0d500610c56063823084ff3bac56a414f8a1a376206dc4e51ef1) (q (ReplayFast.packedGroup 6 0xb0c8264fd18022002405848bb9472249a3dfc56f08d63b4c06a839e8f6f22ec24a8fd10e8e1edc3d587bf1b8637ba828c5e70cb6414413d47a18f4218043d248bb88e611d423888baa01f10841a8876f201e09d282ec76b1f2d416e15781c31f1e01b60368e8ea0b3405c29b504989060fb2610cc2106112bde26881eb15ed411e8238bdf20922fda82bc2c302a94156166866a922b245424b4f1f9e3e1d1a829c36307390ab615682a304ed412e0bf904aa047408c348502f88de19aa811d02308de0bd481750518ede0d42827c43f08920e6a826c2c712692a8e0a58aa29e1b08747865047a08e355c1908d70a097060c1075049863e2f9a823c32d06723512822c45308a2267a821c45508a2215a820c4f30b0940fe7d3838e9dc70b2c5918af31dc540f616d87e0986b07dc0fa8c34a07733741838dd109ea09ea0aec15d1bc22c8a81cc135198940de27484ed04ed3c362838f0ca06b115422889b09123115c2298451112130860248c209d830b24760484d88a611444265033801a003c818c2cd205f3f7c335477388621dca816c40b0fad2476239891ca05711ac1c54b1b84c22c6a814c5690ade0c3a58dc2b904c62c6a813c2cb15e609e413b817f16454096236838aa0470524348863108de1132810c17f0302077280fc2ad04f9405e0bf9016a03b227451c8860a037029400f4fa385ae233244ac45508ae114c44a4ac585922b1244cc45508ae114444c4f899f463e22042c085164940660628174a02f06040eb50158d8e28e2809c2d712ad40466b38d81065a2fb2807ca2304ed40362788306810b0314247808502e9382e23a8e0b02cd3cbe55286829a83192c12f8f2e99bf13d43034c218592010c0238ac8810b0214592c59f073d2bfe26084b50c0d2b562b98d40956f1f844e7c2d7129d021604282d5016605bc16581490d0a167c244864b01aa030405e8ac1139e0d6c236844d02be03fc5918e17099e0f0a4e7c41301962b0416587e1139e1eb459149cf82be1dce21a839a832730840fd8cde810b03742cf84890596192c0a48de7018e035406080bd01b22b04591815f089e104c2cf84890d0602143b98ac10596192c0a48de7016605bc3428b2504c2007c4e7819303ad273e466889b0ea30b5c3f040cb88aa114c22889ce810b167c24482e102920b2c325825f057e021455b80cb07420d8412b825103e1032e0428ab70912167c57f868505c21a0c80686230c3a0b2c32581491bce097c15f901101fe032c3a881f1154a15840cd8ad48ea30b2c325814905c212242cf8685202203fc341861d195e0f0c12f82bf06c21d4255bc363201d02160a482cb0c960b8412f82bf0d0a12248069011010a030455b501185960b8412f859f09122c943414ee382be007c21980f4810b031c2cf848905c21a0c30e8caf0d0a0524165864b04be0afc80880ff078602140f88ee30ea315140ae8750a023097c1658b24a01f167c24483a0a01b1a14165859f09120b84341825f02022c92805cbd702763202592c2790be22c92804ccb317ae04bc6404ab7829203fc0ae8ab6964b3d5c592500792260b144b04ab580222ad27d1c8f5058a23027c4c8ed085623d25a3cdc31b8e079c12482dd168d3bbe1d48eee8de31bc47d146f38126155c3794a0185ae250a3c6cf890f1916be0de85af04691bc650086f09503296c6f58a80862b06c418a50059bd61962801c14908de2e22800c4f70c113ace00c82651d653ffe20d8d3e9ffb12143404ab39bc22acc2264aef859e2bba7e2c2dd1f893fee7ed86669ff3371c4a14ff5808a083278ec2db1e392d8e16e81b105b611ec4fa8b63051537c66f885411fe91cfe168873e9fef0b4415f4fed89e615f2758c2e70c96052c6f38dfd0aca3ac26dcc24703620b746dc429f82fe06040ec425d853e09747f64ff5896a16ca7f9c52f0bd9333e1708cce9fe311ac2b78ed29f970eec1e74de98d0a223a500cdc314b51bce7d186f314012c7e0d88de8845b06c44638235056a08b20b2c165021a3f2c4fa8677163d3fb614581a704453f6610684f31fb13fae13282be9fb300ec0d14fc59b8e370c5ac82b5168d3ee62768210968f0b6c5a34fb7802207c2553c213041e01047b445a78b4e2a9a11dc2cd047619aa7dac2cd001e3f7c13c804504ed2e6e0ad8b9a9f5711ec16d816690830b6c4204f9f8a460d4276cc35b0b620e8204fc1ed013e3b621bfc2f706fd3e6e27684e904f533ce2418cf29f33162405982349f27131c25f862e9ecf13bc2bf467d9f8a19f424285190c5d08b633b822c8197032c7b34f898d561732681cfb305b611ec6814ee789e615fa2d4c64f1dcd08b6116828a823b16a42d784d0822f047408b801e9ef301b41184f67846a3f940dd801e95a319345684ef5846e08c428b8ef4965f11b41658b2e9ecb14bc2f5453b8be214ec3034f63877e113253ec1a714f93d760bf818504ed2e6e7ab8b9b04e90d761ae839096b311ec16d8dc71b862d627abc27509ee09e27aac61307e93d2e27b86068abf0d6c1d085950abd2a8e12f8aa29ca311e41ff8e50847709dc279823a9e930b1421546758f1e19d27a2c35d057d3cee07881049e6711ac2b7866a9e5300640824f1d9c7e1e3c36c894283fb1bcc0fe4f15824238e2789c06902493c16243816c9dff117407e841107a510a636286c91b86) (ReplayFast.packedGroup 6 0x27da121c05d011a14740ef82fd0486278c4f5808d13e61404046831f0c72283431586411d0618f44fd898f141628441f38f23140d18ae18f80610dcd112e27b84d684870bf402e864d0c92190431c863d1e96193441f8b7b17462e9456c83e719b2014c5cf8b5104862dba1c4c6410c7a2dea17ec4f90c9a192417e863d0c0e2b6217ec44b10e2409c27c864d0c920bf428a860709f201241878389084f18f45b74389865a3c9c3ab863d173e16f43e68427147a0e245cb42fd90e2112c17e862b167713e426bc64d0c92181a17ec32d05f9112e43884f9011a193432489e30c0e409c0468a0b09ae18e44fb8a0d089614545034871811a21c44f94a9d8c722832438c08d0a3a077c4388a83968a254c2f18b5c844318e41104a7f82822b2a438c08d0a3a077c53f902709f62b0c0298a8310e21d5a54cc14116752a0e814842694ff409c2da8953168a16dc5a58515043318e45ab414f8c9e192c2d98219029d0c361ba8e5480bb0c340e8805d14fe06b431c805c92a7193c324895294ff0744046863913fd263e32786490b6a16dc5018953840e3b9a315c63d174506b609a8a9080bb0ae41598289011a01740d6451b865a0ce458641ad8c9a192c0d6862b141906b609a864d0c9618ac54e405d811a01744f1813514fd0176046805d0a2a283409a8a9c80bb023402e830d03a20ae41598289035a146a18bce53195106b627d81d1011a06b43768717062e0f544a98a89026a27ca4a9c08d03560c644a9832d131b3e9c8074953863202344ff869f863e3e9c4f543178c9618b2186c2b905660a24046843f088a077c6fa830d09f6149428783f5062e283456d8a9d16ae1a7c5be83d7174d0c5e02e82b305720a2418b82bd056608cc3258ae515862d2c10e8950862f0af415982330c960c5c53f8ad707b625444c7858b13190c5e3258ee50dda1c5c18b8a9912a20874541495192a2185c4a95063965a0c84508430d82fe0ae41598289011a077c2768df50c9e193481384d103be0c3421f844507ea0ae4159828920ca418c8338a0d16ae0c8459450678c96203a832c2b905660a2429783d7087e11141fa864b174e203e4088617101d0f5e324864b094a1a32186c2b905660a2421f844507ea0c345618acb15b60f5c407430da0c210fc22283f520ca2a74547830d151141963258811101e185c506813716f9418e15c82b305122032830d06113f62cec1908b18a0c341844f5832b1619418618e833713e537d6326864b1be9412e31c8ba6a06740cc58c833116c140ce19a833b162140b6816832506622c32816cb33063e2c42814c3191f4d0236224843f0119409e327864d02fe0bc427c84d0a04712cc31e8b96a04313fc2808ac2a03318e456d500f96822c7419089fe907f136426b8b26876f0dbc26e883f076d00862868a3f1b9a00827ebc1f71c9d305e0fb8c1682030eac2a98100862f017c1ed83169f230c6c1b784dd0626000472a4f7b8b1606ba7aec2c50aaa0402797c2dd1e5d273607e8dd31bf22732380c0651e351bae06f8c368d7f170438044a9805a07d448d86eb0d7e12a43718f7a8dd728fc48d8e030dd53d3e7a78bfb027e2eea7a7c1410276328a4a4c9491e9d36ee09c8bc8929325241918dba9e9f352c6b9832f1b753c7e1028a1e9cf3014c03947638a1a39e23a2c375005e1d8c3a24e3d865e0c8c6a54dbb9aaa0c746b74949929235724e6c3f913b5252618d8d8a928b11d424b8e3d13f924564a48559139910ee21d84a6919711cc48a41bf80ce06fa426c5531b7521162ab88ca8fd3104c24c47df8b5612241cd47d78ac63e42200c47108021252035c06b1fdd1f2616c891c8f6f114422a890a81a30b8c06842ff80aa0bfa3bbc05b0fd1197615d80030a9a0aa410945dd89060e721ccc47b1fad09fe0348f4e84d701843bb410188aa251204cc085091e02641648257020217542cd8595209609ac05380e7072e0e64811426b8826026412b81010bb2168c537848f04d602ac4488589010a3c7a135d01901cd0266042848f020216242ea85d90b3616542ee884d0c920b34422814908de41548198099072e0e6481190171bce0b543ef87d7205a114442440998c0a05241668649091e039c0b7809901520c3c13f902103c23f7c32e826b0906403c1a887b684ff1814301827f059a2e6c3e48af2908b123c80c884d020217742ca859b0baa123c42280e69e3f23dc78f8848908b1df481988449e531dd41f54f1f85b22332424c4731e3e1252422c1750916182c830839c8f7f3ca405841019d120402294c8ef02bb23dc78e889a82030e7c05e80c1018a1dcc2948085091e03540ba82cb02be0404426815d0bbe196c8148353204e2b0424187b78826411c42487b31e3a21120aec7bf073e030405e8773059603540af87b70062031c06280b3209e02142f3905509d209cc511834f02ba075c29b484d891e021434847b789861314591415d820203fc16581810a263fbc0ae801f0906104c7ae82d5109a1eda82dc0d51da5414613b8fa104e93d760e48e1104be0afc13b82750d7a416a6dfc2c50cad14a6294839f017a03040628085091e413c2a680030bbe1a44166856f0cb63d74210841b02ea4144241815c8a53021424785e70d221dcc210841b20aa14bc29185290906180c5608dbf0f8a1342830c3630161417e1618156a09b))) (q (q (ReplayFast.packedGroup 6 0x6840f98f0714e62e2a0d5c4dd09fe14843ac8dfb1e6a0c3451640e1803a178417f864f0c9a19240708b6909e615f42da86e516ca13fc082cea3079603e63038b6e81c300742f082ff00ba112c07c8279035613841e588fb0fb21ab45c3810501c11ab602e864f0c9a19240bf892109e628cc26885230af909e607b805d055610dc045837102be23fc07e886a81f31784225801d00ba13fc13c837110e623fc2e485bd07962bf45cf80f9172d09e600e844b01ee017415582b903560f2c13c88d88b1f39cc8274551920e185c480420589fe170c74141ab80ba2e5c4908a3c81c30bfc02e87631242280c02a8029117a1c22020c5230d19007602e80411efa178417f8649003a2dbc07081ab145a08141a8858e840b01747be8b6f0c9208143e18b68840b13b432786490dca15f20d5c05d1efa2dbc27085e105fe193c15e864d056619240bf892116d20814574855109da17fc1a781ab0fba1344289850f158e08cc5b6821d11a106ae1fb864f0c9a2dd40d5852309a218043ec45ff8c92163e47d860111f91546175864916ca0d4427f85c511f61f2c47e88f90a4217fc2a886ac840b178417f805d0c922a4c10284ed06a223f447c85591185038600e80410e4a2ba42c780e11459163e00e85e10082163c5b4805d1efa2dbc32487c386ea1d96482860111fd1c962f0823d0b1e01747be804505fe0af4155872516ca3db406f82128e4b2da45b784e109fe408c3ac8dfb061a037c516430d805e0c322c7c05d008a193c324892109e61f0c2be8a2d15d2163c5b685d516e9163e17f858f01b2292a372c5df16e9007602e80411efa178432786490dca0dbc1b8872509da0074082857d0ba6413a082c4ed05fe0174327864d02fe2e5c51b8a9315ea041426885130a1e2b4c1e2cf53172904163e787d906960f145bc401d808a01747b684ed05fe193c326817f0ec6248450180291dd62e5428784d1003a029c082476389da0bfc327864913ae28dc014857d0ba63bac51d472586e20dbc02e8f7d0ec61c9402e8921140604d47668a948ec701747be80df0e4b28f431e8a328dcb178402e88ff0bc2017432489050c02010402e85e10c920bfc7be864f0dca2e3427f8725172e2484279857d147a16d4439472589b213fc2e185210eb21d5c6fd8e531f211c561dd8f6f1bbd1b9602e87d50c9e193415982b902fe13b426885130a220a2c47040418bc2299c372864d0c92181c53382ff00ba193c32682ab057205fc13c88d50346003c01d804109a227741a88a150f9a143c53c46e580ba0aac15c84f31eae29d41b788d68b231d942c843db8c2610fc15982b9088a2a441fa828d07b6239234fc21d119d0bfe18c82ff0d3e33743728715064e0c84588471593ee0c6c4f546e585fe0c6434f8cdd13e61d8c586469f86323e9c2f0c05d089210dc1c689210715146e28d89f3063e27aa17fc2ff00c610fc224839c86172d0458e831b16c90bfe18c805d1d5909ce02e8449086e24e478f839083930ccc5b2405d85fe09cc02e8135151204ec3728a6280bb0174139863d16a10176139805d03922d0217fc273011a27ca139c08d04e617844f589f700ba0724046827313fe136418584ff038a279c2e48a5d10e61d643ab89d71bf6394c7c882ff09e6280a17fc4ff0c9e19246548f910002280c4ec820b05fd178602e864f0892193421f82f109f239cc1cd430b80ba0724046827313fe0c6434f427380ba07240468273101e01740e281c904e62bc4327864d0bc20bc427c8e731716203438a872516ca1dbc1b2830a901b178481384fb1df5178602e81c904e6015458e80290bc201740e488108bc301543588e530bc23c045c745e180aa17841ea831085ff0d942c2427380ba09cc81385190c7a18e459d8ba284e718f402e880d05fe09cc5bd8135153618e45d1860f87ce1782139c05d0c1e09cc17f813b026a29b452b8a2b0c7229ea307c4f70c9a1924307480d8c7a2c9c09d813514be1b9454246338c9a192c28c82870c651786326864b0a3218a217ec9f7067627ea121c5210bc239e207cc5d712a5017602e824301f2409c567808d1682403c315880c81f30bf4121805d159e02340ef880d0a2a2d045c580f914661f345b24811811a01cc407c319131903e65c58b4101ae293407c832716c92036121805d05fa2e3c32686490c6e2e348008273029f04ec538405d811a0acc15c805d0a4a1444293828b029e25f21ebc6490c961a3a0a7cfa7029d06ae1eb8b60829f41841eb906316b901760bf84ed03a20bf402e808d0c9e193481384d1029e2c3401481ab0ec70ccc59941ab8c9a192c0d5862907ce2a620d5cac300a62d5c7c08eda829f0acc15c81ab06421d8c145814f05720acc145864b1022203c297880c901f0ae4159828b087e192c222880f07d60f5c56e48119022185c1e3414f96022b6c406852f029e3d4c5d0476383560c84326864b0c520f541f38a7f078f39643b141ab8c9a192c55f850d03562ca431483d507ce41847118ebf078d06ae55f850d05660ae43098edb05161bb438b864b1022015430b81ab064e2c4217ec243011a27fc0e889f3107e409c17e89ea907f278c286806113ce0af4159864b05721444287828b141a08cc5038ee5043a1bb44a887171ee51b9e1f386288c571434030864d0c962e6431442fd93e6278c72d89f30636) (ReplayFast.packedGroup 6 0x356a2f7ce61079d1786242844c84e709cc17885e117be2f9c18d8bec8bc30bc42f08327066635122f0c2f11a9a0c846b345db88ca3f8a2e2c47f158116466e68f948b1f018410e8eed0ecd146606c8c528a0f09cc17883f71292350c19a8d6903a6073c0ea80b51a1a349c01a84e50a3235b410e85070b1e16d42ef8d6b0a7e3f5c2c886dc8b1f0bc46a183351ad2156e18c84c3097614c228cc2f11a860cd46b483f712920c6425d8f0e84e709cc17885188aa3037c06c8c2b095231722a7c3391c85148e06c8e248a3314645ed832317b91466197831d17c909ce19b8272878b0f146e944f9a0ba28e226ec7490d8e27e226bc253031e084226ac0d9069d109e1a78427069912be2528d548897329441042ff85e6122c17f427988ca09e2213c07d0a650f2e2098494878f358c3e043c58ed61fb21cac59f07350c3632584811bc10bfe062839c84f30bcc1788fe3071a1534045878484e70bc419e832b1a8509ae07280df186202d40fa8d30845712d425f8580844328fc257855a84330c642738dec840b236407e886683170b142aa84550cb104160fa802d06e6062c725891a80a737f46bc846702e90076082805316c20074813863b0c822dc42888b64820b0814029810516c9081600e83451f4d0416029844b084d03e63208b7880bb18e43208b7c80a7023408289f3020a007481380530a26146410c8b4080a70814082805d003a287c0f9902701f22d045728ac30a1e014c35f8b4a81f3081408280f9003a409c27d82ff00ba2d144908a2915ca2b0c01183c70c7208745ab85151695081608280f91505041600e82050c9e0074178864d09f2163c07c801d204e0174110810504562bd457889210a1e28843e68af884570bfc00e90270442041407c84fb00ba09ac2878515170e24841158e6484d709cc07c801d204e017417f8f53172a2e2c490851104f22e84011826a820b04144ff422185fe088418689e713c63d4c503430d81f2017417f805504e60c34039802304f224841e28af4861b17bc358427994423d4c51d427381f201745698ad712421f3450e4221803a409c28a827320320074813851501f2088402a82ff04f239e2110c51d00ba08ac490822084f30bfc67b422b804608aa139c01d204e145454e424387da18b2115ca330c722902102c2730edd03e602e801d143e1dbc22484370a9a02ac1c840418a021724121401d808201c413c85e1003a0bfc02e8b0d01f20d441028b4512423ad45144205803a2c3407c8279008201c41a885e105fe01740d5c36f11f103e6020801d161a00a413c85e105fe01740bf84ed03562d1426e836f1caa1c2c3b080f903e608ac5a582050b6a1dea115c5b91e0d03e600e8b0d04f206ac5a2836f008200a417f84dd1caa1c1c3a984ed00ba193c326817f1eda003c26885110a262d5c76d8ac2808309e42f0801d02fe03e42768b0d008206ac5a2836f209e0816327864d0a1e134442885d916b906ae00e85e1040a177c5ae4041803a010457282790bc216d42e382051689010607c801d13e628640f98b0d09da09e42f082ff00ba193c224843f0c9605fc0208a93168a28a426e836f061a1c2c3b0822b0b6a16e40d58b4a8457193c3268f071696143c2ed885109a103e600e89f301ca09e400e8b0d168208ac5a282ff00ba2b941e58a2901f22b0c1ca80d3149103e6827805d01f10f2e2e184d90e8a29641e58b4b18d62922115c01d161a09e42f082ff00ba24840208205045628a457285b503e600bc1b88e470e1637ec7018759123629241e58c6b0eaa2d2a1e5d02110e50f1e0298f8484f30074599422b8c9e19248204207818e0e7207cc449087e03e2102c64f0c923fb20d5c50f0b6608ac1ce40418c9e192427982070b09007600e85e10c9e19240208b2109e615f482785d51659010600e8041163a135427f82ff1622170c290875700ba112421f85ef209e2afc07ccc6b0739010600e85e105fe0174327864d0c9205fc27681ab01f20104594851109a21f743ea85530fb506ae327864d0f9e1344082c50f209d01060bf805d05fe007427680f916221784325804106e628945498ae10b8e243c49d8617078e2afa07ccb2d01c3176482740418c26193c326843f0c92192c22287d50aa213441f5841700822cb200ec5e105d60bfc02e864f0c9a1924325817f003a00cc07084dd01f213b4082836f11f224143ea87d1120e3954268870709f6143c2888523120616e42a78ba10c2a1a6a082c0f909da038400e85e105fe01740bf84d70c9e19343248b6f0bfe0f2c3b2890b0fb2154c2688523121103e6070801d0066178417f805d0c9203e427b810509fe06ac5b783cb121623fc2a98ea283573cd46f98204820b2d945c6836f079623fa07cc0e109ba007401985e105fe0174327864d01f204145b2836f0faa395448187070b721d4c5c58e731c462b3a082c0f901c2178402e810506de170c481410589fe038426e801d0066178417582ff00ba193c32686490c9605fc0828a93035628b42db8375061a2db448287d50fa2241c383854f09a21a6c28a861516e1041627f80e1003a0bfc326864915d2171408240f981c2137400e803305fe193432485b504f213fc2908ea30eb20f2c6fd8f3501f109e62da80e109ba007401985e105fe0174326817f16ca0dbc47c87d51caa0d44385803b0ec2)) (q (ReplayFast.packedGroup 6 0x28600780a11c690bc600784f3060108660058e9a81af035c10c8c3106de309a10cc37306ea353206bcd8318760dc46ac401783ce092411b400f802e035c41583950432035c17986bf05e20c6400742f381ae1a6a178c6bf102e035c241841b05e1005e00b85c505e6141c25284a1093a0c34158868085e720842e28017099212ec26682f30d2e181c6748175106220dc3a286010afa213440e42f38b8a0bcc39285c485e705d424682f28b8b005c2e2882b0f2e208441e883108a2102c23984950e8e1d246e38dc30d8e296c3fc87990fce1e843cf816f0d7e1ec416d8943090620923d0c0fd20ad1e6600b824903ce1e643d882e31c191e6623984950e8e2d1c40542f3802e0bcc06283a48f2f20ac10cd04305e6208441e8219081611cc3cf849502de1d1c3d88dc705b6250c412848307311e4e12c85368ed70b84340476788e6296a3abc2d91ef51bce053820c8cb30b0c76346578c0236fa007c483001d185616d89428bb711546df453f816640f2007c41f001d1356063839e876707ec0fa8d3485e3005c1cf82f109a90d9e2398455058a0c5e353865884f30af441f4207864a0cfc5ed40d78b8a005e103882b02e6005c1b382071056176c2b9853f0f3e0bc41798465071a175c2a68003061a0c5c045858904f2215c22e80d686cf005c2cf83170f6220f4103882b002e1e7c1b3884f1d5608621b3c20710561b146e3884101660bcc7374317840e05c441542ff877603f41b3873a840f0bfc18b8207002e16242d183b30f6a1eac22982d90897104c42443b3862e11cc103858905e63ecc16d878f0db205a4059839d0906104c424845310210c5e00b839510790bd66aa8d6f06422fd2103c20706ca005c2da82f305e20bd43ec90250baa35546b78d8f0de613fc26c8e831e321d5c000831685eb005c29f8207002e0e542c483b308e60bd422b81af092e0a543a486c70c2a055217ac017072a0ecc23982070b121e9422a81af092e0a543a48dc90f42195a103c01705e60bc429f8207071640941c78e0505ea005c1ca87a90b120bfc3be87930166340a17ac08b089e005c1ca858905fe035a103c2ff040e005c2b9854d0a7e0e542c487450f521e943cb879308aa0b148028fb2840f0bfc22b80170ba6175429f83950b120bc4225885f0f7a0b6c42483f71c7a2b3442340d782a21d9c1d98fb308961e2c3f986c720bd005e17982f1040e192c3b5801708d640ac1c6854d01c61f3a00bc76b040e005c41582f507ee035c0a88457089612242d8860b05fe1ff405987510ecd035e17f876b0e8a035c3b3476b802e20ac3ee881d075620c206bc207002e20ac32582f507ee0bcc17884890b62182c3b580b30f320b5c3f0844f1bc23f8c06b838c885b0374216484f8f3e1f9c51c881c8fbb0bfc10385b1040e005c17a848905e60e74059882b07ee12643a38dc70f6211d43ee8168802f081c17a848105e60e7400b80d509420c3406e8030908702ac70d483f803a083a3d9c2db10911bce17885919aaa35bc18f8d8e840f081c23f848308360bd2261c0f70116054a103c4c3099216cc17982068a37146c807442785861bca1d9c59110bd0bd617f84c309760bc421385890a0e20ac00787b308ea20fc3a38dc305ea3ecc16b83b2907f003c283882b0796114442142f59b86371c283882b05e60bd423a816702d23ecc08680b320920e74244894310b120464a1884e901f11ac2bf40d78a9a035c001480d827631ca3eec2d70ff11f6e1968bdc8fb30bcc17885d320491f5638f874c8fa3100c0898e0a8f9f000c76247cd810a2daa3e5d0150e911f0e6fc8ec68ecf1d9c3c9476b829211b46f0476788961ef21cac2f309120e523b2c4890b660e7a3b1c01d1eb51d8616885710cc91d561688d928a7f11ac29f474585e60bc423680a907191c9624486be8e1311b4054815e8e0f0b4c0af46bf8c9205242378de08d6335541ba8c368d5b37e424c469b85fe05d230ac44b01fa215a2ffc2d91091141e25d84cd02e61e7c2838467106e3a5c41086070c02104407e8ca08a7f0bcc1788fcc8a0f14fc283847f0b8a176425341a383a6068a2c8c44b0f51154622084a68a7f141c26184bb05e214c4299807d069d148e23384810d0e129a283c2f1069a003c40b42739a5a336c0fd8c1c8433112c41b400f801e086418c84c3097614fc298800f04e6154410c85230a7d003e10c82730632005c007831d065e141c03f455b89be3f5a2a8c2f1129114fe178853f1a8e0cec6a1453f86520c8c6a7421984e60bc435f85510c2a07540e786b1043234242ad89490b6a18542ec85df0bfe14fc6ac458f88ce11f4253455b8aa20bc42ad861484330bc42a886bf04e618540e9869b039e0c64261831b006a344c030858f1b061ab410c8f9d1b1216446c346ad8aa20c6c2c78d8305e21ab430a458f8aa209cc35f82f10c2a073c18d8d1303a61a6c0ea86b10dca0364630453f8a7e163a2c8c5911dc91b960fb80208b1f14142c7455184e60bc46a286bf0aa2343c0e786e48aa30bc46a2870719d61afc1398d67066235c40ea8d2901be15441b88c2a8e0f0bc46a286bf04e6074c372cd710662359a116c2e104591afe1398319002e003c03f46b19a620c6c69046ad8bbe252234dc2f1182a02d2316c1f51875185630a8d4d063e360230ac3250636355a2ffcd850636) (ReplayFast.packedGroup 6 0x10540908127024a1eb446387f702d60a2c15182e110723eac36a86c3028603dc13a880082d70b5c08686130c4a20e423d8fab0db21e3c620839e8243105418c80d902fe05c40b58827100e048420f826b074e182c40c428983020a241478806853f11bc3834289853e06040c288070512133c31282df0c2614740bf88390f5a10544fe8dc30ee2190c2fe82ad10011bb617c8d4e8a071b1c6e485028dd3167c3f746e78dce1ba4647833319091ba61908327190d1b9e5da8bb306362eda314c1490c920b4c6f344cf898a0604267818505120a3c17086288dc71a546fe46dd8c4a14f22a5c55d0dba1a04218843d1bfa0a9c2a546dd85460abc6fe84350a951afe1598e328d6718842f2469f8b421a0a34dc1b11c551a6634c8bc5027631c234cc131026a2eda143c237050e08c233cc64508b61a82320c1ef0fad18ee03a80e6881b103417c845907a518ce679839f021a16245af463188e21482315c6210c3603e2307c40313b502be237857b015e3b4a2afcddf0abe250a178c1e705e118260f3801704920bc61188de505e208322f2c4850cf5178e2338ea88b8b1a1c2d3c2cd0ccd165e24084670cfe042c3404561822639422afc72d0da912ce2d585a501f1082619984b28403080410482be8a77390474c4525864a0ebc7338ca8812f07e404b4095810202547d6410b8a2a37f42a0810a8a43114424a451b88f6136a283c6c50ef2140a056c303015a0e32281c7c10fda022c2a68a2e89b70b6c6e38dc3108219cc0598589146913461dd847107bd133624483610b4a0e821c9c50307251326021804f061e12ee27a866a801f003c797449d801e2b12231c00f15ed11160079030886f003c57943db801e3b8a1ebc00f1645045e0078116823b003c08e438b801e169a1c4c00f1d150c5e007855e8617003c5394301801e3a3205cc00f01710bf60078ade8573003c58442b3801e2a92155c00f15c50a1e007830084ff003c2b04279801e165a121c00f1fcd083e0078fe083bb003c7ef41c9801e3d820d5c00f1e41068e007827e831b003c73f410b801e042a07cc00f09a1007e007801e81c3094411a408d8076068a020c45508e60c5a01ac03500821294318405d807a0c22020c041011a193421f864b088a1dd402e4041811a038414380f9011a0384020410599f237ac4fe4041803a19044fd8aed155a2b2c26d802700822d8207cc08d0a3a007407081dd006a04140c685e301f2112421b83890c823e845b08b19071606aa0c6c64b0c921a3c01a4105811a147400e80e103ba0aac15c827511a90386072801d011a14740ec82ab05720384032870100fe09d401e903311a9038615982b90512017421f864b088a090a046c105011a00d42f283d6811b04140468649006a192c0c680e1035b14ac347418d801e0074327864d031a134428981ad03ae14e20d6c52501c10636262905882ef139c2be414f80ce073c78d4105806a007415582b9029e06b40c681d9020a09d406f8a71003a2ac457882bd08920aac21f84370c92192c2228a33041a1cdc0fa8923124a21b409f813108c62ddc54884a50c1e247c5c78473092a1d246e4863719f104160d6801d031a0764033829f15e2003c01c801d156205dc15e844901b2037c526808914662d940828081003e00b40fa8b8701d203b40c48a910dba1b8402b8e030d32246c1748365179e2c720c6c20f163a072446a820f163a07240d6801d05560ae413a803900fe019c0c68b40841f007415582b920a2083a0e4c2f704f106b600e82ab057227fc0f081ad04ee23540e4820f95e20074558820f117e07dc0fa830a835b007455889ff004e07845788b4105fa01540c684bb163a139409d8daf14e228cc0d68b8f1d9a0f6a0d6ccf50359063657882bd05662b3c24e8b8f0c5614540c68b8a85fb0bf428d41c983922c720a7c0e513fe053c0d644bb803a1934155864905723e8427a82750c11053e4ff84bb003a0aac15c84c9029e3e8413b8e28899303b40a744bb93fe2d0402a8b1d0a3604ec53884bb1d9a28ca25dc01d15622d94259ca431cd63e92185ca331dae2e1a17ec64d0c92337a143c2fd067e0d045b04279a05a0c2a107c01d057a0aac1068ed704f103860708538831b08cc34f4035806a0634324864b172618f4825853b174900d65ae800f0992060401a801d1572193c15e864d05560ae41438b930a26134425d84eb09ce40dc0e69063173a2c1410781f712310a1e01a8a1109661324143904a8993007455c80351422009c159864b05722b74145828916ba388c3748e211f2a05045d28b8307ce1af43ad8b92897700d415582b909d640dc83188d4896704d45504035897600d4264801d0556192415c84b3174a09dc26681cf1cbe236a266c64d0566192c15c828b0512144437344b38c9a192425944c9806a06363268649031a12ce2748606831b37d45d38637174900d65c984bb16ba13fc00e8ab909b60394582864909923a9c5968035063e06343718e210e1a1d6472a852109660d942da86b3173913265c9863d174912ee25d8add0c9a10fc32584451e522e0c2668633099113365c181391541132631d8ba6897703945828b8309761bb438b8b5d0cf20c8c5ba44bb96ba143451f80d914a9127615982b90c260a2c46f439581fa054a186c2b5054e09d20c3c1f5030d0bce007809d2035))))) (q (q (q (ReplayFast.packedGroup 6 0xddc17482ef05da148420d87470e921cac1e783cd01ee17f40af87ab009e2c5c589873a885f0ddc0b787b888470ddc17782ed028e11e408985970e721aa436d8167053a10bc2288828878f1a1c703437985d20bbc315437786ee207c1e3883508b60fdc17782e906f10f1e1e38377103e108c40a83f705d20bbc26d81730f3a117407e83cf0e621b3c32c87e51d561cfc41783a91035136e2528376878f0ddc40f83f7078e20d43498423102a0ba417782eb08ba03f41e7872f0e621c7436783430cb2147c3f28eab105d0f1e17482ef08b60de630083cd0e621b3c4fc869286ef1a4c1bb883b103e108c40a82e905de03f4207845d079e1cc436789f90a4620d21bbc423102a0bbc176864709b6206c1e384db1036191c17482ef05da05cc0b8879d0f5e0514230847b0e821cec38f86c506ee0de451c854d01161f9440184d70f8d0f1e1d4882f02e605c43ce86ad0f5e118423d873b0d8a1de451c87e51d5620d416383c689b7108c40a82e905de05cc0b8879d0f5e11ec26d881f0e52117420786be8d5b05143ce45078a36141a331c35b08ca15bc3458ff12056198c0218dce8d433dbc1e740b9a0922b9c67983bd077e17641a68243060a02e2211c42302e21eba314cecf1d8d108e35084230c52148c41d400d84920032211c6470c521ab421188228d5b11ec16d86338c6602cc0b48a050db2184c3c78e711dfa385a350c6ad1069108e175840708461a82356c693194a207a350c14705de0bb423c84070d421cd42cb469382e61e7232fc5530fd9108e34984228c53105c1fb82e905de18a439588230cbe207c356883b0d621e7422e86bf81fa0f3a358c4790b2e1ce436d82d307160b544a146ad88f2165c349c7390db6185232fc4170c52208c23c881f028e0bbc1768679106918ae300845b079918a620b862908f2208a314c73507ee165c411460985c20e2a2cbc2ef05d6044c1ef410982b63fd40844085810a1a5a211c4250846185c1ee457f859e029c3d644d188ce19aa1d9cc350765132e12388c6898b27e420586ac897b04fc5d844b3818608d2118c47f1795071e0e387a0801b00341184463801a1822222c00d09a1110600686be87b7003425943d7801a18aa085c00d02150e2e00685968143003405042f3801a0bca007c00d001d0e260068462862f0034222430b801a0f6a180c00d15650ace00683d68533003414c4117801a045a08ec00d02390ac6006838a84ff00341c44279801a0c5a121c00d0615089600683008173003405c420f801a0aca104c00d0f310776006827e8393003413c40fb801a03ea0d5c00d0485068e006820e834300340ee4183801a07220c0c00d035505fe00681a281f3003407c401f801a007a026c20103410056099813d177d003640087c50306003400a8de3030205fc026418585b2089202cc085111d006e15884410d01003626584bd0fb2006c07280e301ba1f14129800d00b215fc2c0405982fe0e3c0c28819071e05fc3e787d700b20dcc1b78c2880b331b46008c431aca0164104400d897a003418787c50fb2037412684cb098a1d94305457f901e386221fc0810e2d061661b80b518c635546ca808109ca07ec35887168037038c00d818508d60d6c3ec8ed30f8a09342bf8185003611ac76987d901ba0ac421f457f81ba192432f8de70882052c31484cb098a0e842d9868702e90616349801b097a132c3ec857f01c60612114c0a91a31061651786968037006c3ec818502e61a5a0c2c01b0d2608f43e287e7049a1f7200dc0dd0f361a1c114817505ce006c1668181030a0e7c33b828b0ffd08a626584c50c5208a41cf479b8fb21e6c0b986948f371f643f587ef105a1e6c3fb8819084e1f8a3f7c24d0f891fae3f5818302fe0b4476a47eb899612f42c0869384a61f1221fc4cb098a0e7c3058229087e122423f86931bcd1f5e0c087d68fcf1f8c3cd809310311f763fb87e3106620640f282c50ab23a547cb47d984b21f123ebcd1b1a2a306c0fd83730fd51f3e05a8c1906e634123e0c59f16cd1ef60868f54850b06cc067c0cf04690a06235866a80af0a1414082be800f015c04080068f6b09947e147b1864e39923d6c24b1bc91eae169902e8f5313a427386628f4b002c004812a8f4300ec7ba4609829a072432e44d1822e27a2118c2dd03ce08c40dd864905a213440e4814d1fd51346168864905ba079c32e8e2d0c110ece1d98c1e87f30fe42684201803a0802056c46d01590e5622e83948f3f052c6d44551887215422a7c3310a9d0c5616e83148e8b095c3a2454b8d0a152a34fc2e50d3d053e1a5814e85730abc15c408d89da02323ccc64917110a66324900284bb0a6412e4797829a3aca3c6c2cb173519f6172867c8eeb403461044638616118a15bc2b716350c5612683148ee300347da402d805a36ba3adc2d11d610c06170830085730af415c45fb84ce17ea3acc6850cd1165e34385968e8b02ac5e147378c923fda392c2e5057d1bce16786f28e2f00b44a08e4e8e1b105c1f8460d8cc637f4166860c8e0f1e347d9464385be3c52267c23d0419107e0b881268037052c00d42ad90823e647d9428f97f6332c0978ca28513031405b416b88ea104c22a84948243102c290401b8c960b9c6f34015a02e005403e8812802b1f8c144810d202e005406c80710302060c00d818502fe) (q (ReplayFast.packedGroup 6 0x26c06a816c90270b343028664832b065413e481181fa25aa407c89f01661ae41f38d8a8b9f155c2e747a7828625940388f5111b91c8612b85890e42395a2e7c23f0b9d02e606280b91c4a1e9a405c12f06a120264e786ae900f0acc14f48059c22166c1cf4803807600e41868dc49003162c3d947d78a2a1f5a3ffcf430ffd1e0607c86350f011ffe241839f0efa39043eb47fd87ee21223fcc5410a1e174c2d947f7827e2eda2f0c64b0bc11c7679f811902da0d8c38e47f389ce3ee23f7c485199d1fae7a186930fd50fc631283f08db7120c66786250db60f6a2fdc3bd0bf51a4e241877d073e39041fa86930c4e1f5a3f5c483073e390475d83f48b7716ec6c247b582361ed23f3c483073e0e7477e83610fcd17ee30f85fa8357077c0d581d68fcf145473e47e587e20ef474244bda016050425e47e3896a3d023efc14d1c391f7662482108fb7063c5818de28fb33cf470c47d79fd216ca3eac50f073d1f3e09d8c9c8f97084c279820c8f8f112470b47c586820cd45ee47bb8b561aca3dcc9b3194a22323d7cce9113e186c1ed47ad911226bc4fc89c289bb137409047a7869a00f41a947a3890a3f223d0c2c9152d1dd6288835289eb0c1c27a8774883311ac18b4255890a10620d5c4ed0a61032612a852b0bcd02e624180b903560324829479d807a39122dbcd8f0b6e36523cdc14d1ec51e661ad839b13ca0f6a3c8c353069e13ac187478183d6084a392c64b03ce1c9238bce17069e1c5c1a947738b3e1dca357c4750d5d1d9672083f48d271214349437988de0b3c13f85ab0f5618d41bc8208874b121475283a50c3618841b08635062d1d3e091811b003d1b360c782550d991d0e63585788e8325cc300896a8af3097c14945678af2159c07c424783ce091c1064739871a1d0c1c843d18c020f4239bc01d1bb91cd67e9854f0fb6350a397c2d9129d1c7608f81ab031a022238dc1eb04291b6e1de8e988d7f15c43d6467788a219da358ca1b0f5615c434a46a388a2114c45b467788a627422a1c18f1bc6084432d8b0281df05240f3810901de1cda249c6030342090c7cf839f01a6018c1cd829f06c60aca204c51d06a90e862a183a086f7114c20482f909261f541bd45f788a2114c4e543c38bee03cc1e146358aee159407c45ef88263ffa255c4b91c6d123638287810e9d0f7617287cc879b115424b8df71f2d001e3268e2c800b001400343ad800a1a8a1bbca2f1e7a386a1a1cca513950bc607e897a85df32944d542ed85c21a245b542679b0640346a6412b966e375c095422d9bca08341788267040105960d8822d01660592175c2d107150ba62bd8ed2850310ac6fb812082af097c5b1404f8f962822002c6bf075a1ac417383dd06ee00142cb804f08e2208c3128808809f001402783dd08ae051417782ed1d7a191441a4005879a0eb4358848d0c96052c1ee800508e2208c6f4882f103e200c1668157103611ac1ad862b050211343ef85a50aea0ef407c415787ba0eac24c87490e5617ba002c6b1075a013c1ee8457028a0bbc1768ebd0db600146f4882e800b013c1ee845705de0bb40a28ebd052e12543a486c702ae0bac5ad8343102a1ac4174800509560bac59c8b0b068a0d1c59f89f1166218d44a38b550cee2d2236dc3cd05d62d3a1e6c5fd009e0f7422b82ef05d21b6c24a87490e560f3440f46db8bfa1ac41d6804f07ba115c17482ef08e2208c6f4882f103e0f34401872b04fe1d2431584990756206a358c6b11075136e17086250b2d0eb636d804e86870f7417482eb0a3e0eb426d83428bdf0f742f7804e8e2f13ac1ed46db82a20ddc0ba46bf88260f72358c3dd08e6013c22b82ef05da191c0a284131d7917be07e85ee8d5b15347694209877a2bea00dc64b0d02006c1518209089a150c6fe454b85a218841eb81a10aee066c564442f8b26152a20cc6250d3d013e1bb804f083210ba315c35b1c2d165e244862a885f104442940ad88da05241ad84831da202b422680bd01820efc00f4423859e029c0af416d890e06ac0b644198826013a1bcc6770215013e3ce804f07ba0de432384550b2e10ba1bcc04f07ba1e7421184730c8e2154228841906f117be17482ef08a20f3a211c42301ee013c1ee84730bde207a211c79d0d5a013c1ee879d08e6191c17482ef05d60bb4211812f160e3af2356c2d30e1117be17482ef08a217bc290404f809e0f72349c62507e9013e0278451103d18c62cc86b2809f013c3ce883b100605bc3d78597053a2024705862505c2097c086828c809f013c411462b8cfe1a0c2cf86968b2f0bbc176814708ea3af226dc4990e361d2a264c74b0931108e22884531095106617782ed028e3af21bcc16f0f75013e027881e825f0b4c23784c9053e011c511830f09e21eaa027c04f06ee108c3dc816f0f45013e02782e905d60de4583804f06f20f541bb82eb025e106459a412f809e0de4228847705d6136c24a82e905de0bac3a387490e661cac1ef812f079d136e59a834713d910be0b787ae86f3114423b864705de0bb475e404f88460ddc17782eb009e1e8c3d3879108e218c43a3873307be0434042c0c50d71013e027808506ee05bc3dc86310e921cac1bc43dd86ee20a2042c37705de0bac42d885d0f7611c429087470e660f74309889f010a2012027c42f08e20f5422882d308de) (ReplayFast.packedGroup 6 0x145429d415f81aa201a05cc685085e0b3434981a1086619942b481a307ae2bea043cdf9024101ae1d380b9019601ac2ae80871faa136c209815f092a22a44d484930e8d057e7ea8413092a1d1c3a48dc30e5637242ca849312c6271c4d9897505ae3e5c30082cb0fc224dc72b80b3014e0dbc3be83d302bd16567ea848f0d2222cc45088ab116a3e5c16c86010ce61c8444e44db8e960eac4ab88a91352104c40040878aba0e9c05c806b091e136c358859f0ee60e7c70b8087082602cc05c80cb156e228c7e782cb056603540af455d82de0e9e05c83a7092f269c4408ca5133d0e9e24783a702e9124e16d872e874f02e403583a70f4e031420980b9019602dc1cf858913121ee42ff894e874f0eac4e18889194a26ba14cc4830ec902e63f4829901720e9c4d48413208a166a1d3c45300d60e9c05c82990926229c4ce82db0826121a249c4130fd20a6405c8453092e16542cd849709260a644ba44939af215742b48a1b090604bc24945958b2a104c2cdc59b05b6121a2cdc8a105b2112c2c4839f1f9e02f406a8807114516562378963116a104c16b87e101660e7c2ca859b0baa0c5c4ba47e981723ce2397c4831b8e370c0b48167016604341cf8e410b1236f41fa44878fc221241e6c0b31c1102e61e680c5016e02e414c849708a6121c0a5877d073e39047f485890b361a4c4ba872f08951a4e16681a10ccd02e60358299092e0e9c22980c5016e25f406280b7090e052c3be839f1c823fa42c4859b0baa0c5c4ba872f0ffa02e224bc29900d6125c7ea87e912ae22a44d489a50d263f023f4c29900d6125c1d584530e9722c44af82d70826382c3f08987019b04340664497892e255c4d489a508e61d9c349c78f0e061336090899e892f0eac266429980d6125c14c869312ae0eac4af4693892e01ac3498cf10d63261c1d5897e8d271ac445889a505ae104c22986928d630eac45482d708264114349ce0b0fd61f8224bcde900d6125c266c0c5016e261a24bc3ab079b03140b6c0b712fd043e51c893680d701ac0b6810f079a255a1e9c0f707a50f364508fd508a6125c4b182db0e8e371c0b3810d12c60b6c22988cb0c2606bc2c486af01663a92075c07d084101ae822816d021e3f5424b87471b8e01ac16b86af02ce02cc08680eb035e232c2c486131d4903ae087848f099a1a4403582d70d5e02cc0b68fd5135225d420989c7079a24dc075825716ea2dcc6c588151a6e05d410f80a71b2e039c2cd842100ce01f47df44cd80d60b5c0b6810f0d5e02cc075880f1faa125c3a486c71352262c2668937147222344ba836388de0d8c2cd8595062e06842ea8a1a899b123c4ba81750d620e96302860304860e7a075c10f02da3f5424b87471b8e01ac26682d702ce043435780cd81663d0c349406b82da043c7ea84970e92372424788a9116a229416c8757035e22c42c480eb11661a4445183cd04be227412b8d370bd617a410f821d0a9a318c68a8e57019a01aa075c10f02da22d44658613035e16244548fd5092e1d2436380eb113a28e443088a5035e162445183639f9e11bc0a4864909061d2c2268363100e0acc3da80a081d722944518fcf0ae2120c3a583f50236060c26b889a800b03ac0024299891e167c2178685090a179414c8ffc821f043c24784db021e032c1d28809016625fc59287e8900b11d4065849712fe1d246e487f593123e5c49347e9819611d424b87491b9226244c385530d67395c3008980874b05b445243799166154c3f487491b92395c30088aa821f12140b683a512ae22842298475092e1d34355894f19e2333c342858912be043c4898557009e172c43a851d0a3e23344aa807d1015043e4a78485199e1fd44ac810f10ea0de44a6410f88ea114c24b87490d8e1d1c6e383951d8e024414a86af02ce043c00243a582da0e9435982d7195e33c482284130d5e382c3f5c0b3021a1faa359c485199e16246578cf1115222c43f487490e9a1b1c355889b0b9e227412988ab0d660de445146b390c2228c1ca808b0a850e96242816d091e0e942cf8685085e2dac70982998d660a8c14c8174874b05b41d288a5130e11d440285891032411424b48198e9a1aac49385cf12fd201623a82d70fd21d1c6e3816901660e7a1d2c16d074a114c4bf43a5891e0e940ba837912c90e9645282d708ea125c3a38dc702ce043435780b3091e05d44b2846f074905b60b6880512c205bc43a84c512b1205e49b888d09f226a240acc631a2a086c69b480582da032c06280b7100a262c16c880f9c1206ba402c0c502da123c17386b90b2e0f9c3d386970826203c63347a78b3e27820b6c16d018a02dc4a7474b8886385a38ec6490d2a35e450d84ef0b02131c2a28dda82db031405b816f02da1a6620984990e921b1c264897e82db05b406280b712fe031405b816f05a2114c43e871d0ae2104c24c87490e961b1c36187a704ae031479f82af0426022c06f869901ee054a3d3c413018a02dc086811f100a260407e87a68e3b114c266c9870eae262a0b6c16d02de104c24c8749099a1b1c440854b925619644cf44cd818a02dc0b7816d0e921b1c264c8bb10f905b61738487018a1ae405b8abd12ca031435c810d016e05b440a84130d8613220b6c16d05ce031438e8199099a29dc13d854b0cb6227a40ac0f708261e9a0b6c2e70146))) (q (q (ReplayFast.packedGroup 6 0x5bc0068007009e01ac7ee88b5138a26ec22987d1052a04044e382d30c9205b4201898b075612443a38dc714a202cc1168149091e1a544ba84db03de0a12027c00d00d6013c0b7845313060634452404f801a001c035816f08e6114c247804f075606bc201818d09221d1c6e187671142031c1168381018e08b434a8a1b1af213bc44d858103de0c520d7c3ab08e6114c45682db128a28243ab86af035e184c3a3895b016616246e38fab021a2c7c477404f916206344db400d800e00344e283ab009d08de0c787db098609ea095c0fd1365013e03589bb0806123c34a841b1b150036003845300d6123c23981750296003420184950e921b1c6e4804f099221f44c383ab0eae197c4b2894f13120b8c06181e704923cfc3248118809f114c2398403092a1d1c6e1804f11120eac3ab812b10e9057e3b88444825719bc2c48869049a06c4259404f85be114c2398403092a1d2436387470e66370c51c804f018614ec79f810d0c2e0f84496404f88a611cc201849505be1d1c399804f07561d5c0628f3f021a185c1f08958809f114c23984950e8e370c6f7895e801b11cc22989b7110a0eac5048757009e1d244ad892f1b92030c32f89b9001a260a08ccf79025503be03b80e6800f001c0b7845300d6001c0778fdd082612543a48dc90e8e371c0a483cd046e057c45a89370fa229447cb82d5131602cc4e3846f05a625d412f84930b5203842ce811882bf114c20984950e9237243a38dc30292063444e88a50cde3e5c2c488b30c920b4c2258285092607b407080bf02bd112e229818d114508de11b84630afe153434f43cd88a63f7424a874704a226ec4568fc5130503be003816f08a601ac7ee8413092a1d1c6e1816d01de06346f788a081df114c7ee84950e8e370c456895b0ea2005e1e68fb2800f03bc229806b000e3f74209888d110a112c24a80c30e8e21f46e1866f0b12093c434400781de114c0358f3902960b8c0618fdd082612543a486c7000e043c4ba81e7099a005a003c4531fba104c24a87490d8e28e43a38dc301860b8c0a580070a7613243378589049e230229dc0170b1219ba266ca6105922b440e4400792da24bc53082c903ce005c4c180070391112e446888510c2063616d87d081df114c03580ef08a601ac0a28f391fba104c24a87470e92370c363872b031a26ec4d983bb01fa3b1c1ca83cf052e0db475e418d831a37bc71f82951d8e25620c6ca3908a6104c247892f12b6095c16c87c90896106c4d58589018a15a429d416d9376258c05088b481df22342398413092a1d1c6e188851bde21d2065c4070c2e1f22050c2d70fa101ae0b6816f014222a44bf80a1019624ac03589a506f2269c2d6816c80d702844bf806b04a211d4050825513523f143a384cc819705b405080cb02de22a2065c16d0142104c035858512fe0284035848f01de063411680cb0a7e26a22c2c23712fd157644089a91256267c23985fe82db01ac0508f39018605b21bcc16b1bee062a08fc5571385046634985d5062d028634d80a100d60b8c0618f05023e04640b780b706f21a641d5898686f3079c12481831dea378c4b242b98a561612142c2dd1ced09be0f386f2832b3e2c14f40a1814222940ca80a11e72114c035848f08260a1413785a2850b114c247828511621a5c1d58cf11faa1242142c45304df01ac12a8fd5092908de12882dd02920b3c0f380a71bca1f2c00381dd03922d320cac06b1e7202840ca85b5091e168c1d58378832b22c43a48dc9032a22747cb88b311460b4c23782dd0292097c24985a9046e0c5c0d183bd0c3e157211bc25f05ba189c145419584a20b740a481e70afe1bcc100825f1145028623a80a104de06545048986832b028479c826f130e0eac03586b1100a0b4c46e824d018e25942cd898b05ca14f42d882371fca186c3108285056a07bc15c82b303420652358c74704de01ac7b8839913151a7e3a48dc90d662622116c2dd02920b3c0f380a7049208b400b426f9e7209bc05085ad80d6123c2d1c2dd0292031c36e800d0e39136e2378d7904561a4a077c2d30c920b740a480a70492375c077829e84df028423a8f3900d6123c34b8cf10d621d1c3a48dc9073227144e3826f07563d741248936892719240a482d305ba097c15f81ed0b5206f40dd81a105663d32050cf3900d6028424287a30d3e0954342861b0c421ac43a48dc90fea07742bf40a180d6094423a8f390292124c1e587491b92262c16e826f0c920b4c4ba825f057e07b405087210565028614f87b501aa02840dd85a301c109be16e8149138e25d47cb893703ce277c13786f288c7029c26d42658b6213520c6c2dd0492079c67887ef0d2e16b4168800d017e118c392800704ca06321c0c8b307022272087c10f11191c860918f7e8d7f031c00646b188ea0f2e22983ca892711d4249847508a61d1c1e5469b80d619ce06385a3073d07f651c809303f917fe0908df90cb1172e1528b588adb15b455d459b87321d1a0cecd3f1e1a345a0c6c1830c6a084c10881eb031a067407c421f8a3e3bbc10f85ca8b2b372c78743999b86371c24183991f5627f422187bc8ad30e541b886371dfd15760d08afa8a773614698821f18c10136279804c812b008c04a40c98ada0322137c26f0e6d136e16886be8997079c26543d385ba1a6a1d3c39f0ffe) (ReplayFast.packedGroup 6 0x1cf471f436987fa3f2a1acc6671bfa13bc2c0854107410d0e20b834e842b1dbc10a42ff9d822a9a178c2d10aee13a433542ab9a9e360419b8bee8507349461183711a6d09a60a482cf0e490676368865e80b30a0c155400d913e00343174007833a001c0b78058800f0344003806b1152104c4d08269208a044c23a84950e8e1ccc4cf8b1507c109a61348dc70e8e4114200419b8d0a10bc34984b503350a4e170868314fa0a4a134d01312850166068800700d6016479c82691102268430787490d8e152c0a582e1009e23aa171c61d041e068c409429f90f203f44bc429781ca37620cdc599088101660038881112a01ac00380d1052e100479c826900b2269c3a48dc9033626940c5892a80b309a479c805901a1066e12f819b0592118a14bc8930686274a068c00701a226a210fc2d71ff10676003897e81a3087c068819d02de0a5a14ec61307c10a5e00388a9134a044c5af85890b1613544ab40d1833a100c10f800700d6123c34a8f39134a106c44884010e8e370c3b386170cde36b42ae89570b120342116cee90cb1087e1168677043d08b6116816f043e01ac2fb8f1d0d45087e00389a908e6001c03589a108021d1c6e18733043e185c6f7899f07c23a844ab4269800e25a2116c8910459045e08b86c4845b001c116819d12d209a432484010e8e370c4d4897f1bde097c4ab879f0ab909a624784010e8e1d246e18dc913521a4444089a71bde19bc3f689570b12153412885e8845b0674003822d08ae225c78e8862845b067400389a9043f0634454419d80d6001c4d04195807e1efa097ce4904f90466042839506e20da435041178e660f82042c6c5010a1b2208ace0712c10036674859316a6227c173814b0c9617c42fc8761057e07c4557800c8203044c45240858e5a051417f404f85a2097c5a18380801b2ad435c40078232001c0358195009e04540b7845308e2100c24a874d0d561d243638101001a28e46f48889075621f451c82cd05ce052c325825f154621a4042812f10ea07b42d483d3022e188c3b8412f8b9e16244f0400d88a611c420184950e921cac363874710de0034496410188a611c420184950e923724363810114723e5c445410188e221bc8268059020104561738453125e05bc4428a3901261b2c363871f0e921f34134404f88a601ac003822d032a3ce410f846f022a013c452898700d6104c1d58129091e044c20d8cc4809f01ac2298007032a08b479c846f043e04542098471092a1d3435587470e660464247825f025e106c0ce804f116222ac1d583bb11360a5c45083d3177a27d214bc8b10aae226c11f8eef0ba20a5c453404f88a611c424a8747033a1ccc089804f0a7a08e430983e111d9013e22987d1053a11c424a87471b8e29440508113028e1d2439587330922257c1dd891107f20eac2ab873b0c320d64027837b0fa506763998453113a044c0508913125a2c5448841158826123c2da842f0d0a1a4c26084b50b32106c2208da702520db433e8ccb04a204540ce421f80d6001c11681951e72104c0a482cd0232114c24788ad125e0a7c23a8983136e1254170825f0e8e371c477812f0836087c4ad85a9049a059426d421f8aae0eac2298475092a1d3435588ef0ea2087c11f89950ba20a5e03e8408845b065408c806b000e08b4201845308e212543a48dc90fea0b8c14b889d02020a543e84297891e1a5c2298f971c0e0f32080c935020224ca116c8ad125e26e423a82971f2d06be2798276832b06540b78007045a06bc4b2823911a506be22981ae8473031c12681b104710a7e23782d30d0a286c6fe84ef044a260a14bc7830e060f2a134c9b7075628242ab837c84030bc443d411984020a5c08c816f00d6104c003898308a611c424a80a70292192c1b682e5049209bc6ea8e9f04d2153414f869e8233080414b811904a6237208cc0071e720b9c0a5864b00d611140f380c302321ae2222c06b000e3ce4164876d11ba063c0428ce303ad0db64a780a111490806003864b091e0a5c12f82011bae1e7c0a4817484030a5c229806b06da11142388403092a1d24395814904be0b2400382e108a6029c0b7849108960a7c07b8ddf0bfa1eac10082768897114c0b780a70922100c1e6844b077611c4035848f08361a5c5bf8c3d0cf20da46c5444b85c6001a222c16d11dd0db614b800700d60db4229840308e212543a4872b0d8e1d1c12f82c9000e0b84225844502962d0c1c088ed001a21a21c0c25f05c20e02222c453080611c424a87490e561b1c3a38445001a124645580a112b1112e1718453080611c424a87491b921b1c3a3825f0592112c0cd87ad0922222c2a98e6d0ca5124639586c7001a26c4231cdc90d8e2baa225c453079a111432f895f014222c20cdc18f0c960b2455181e905c2097c0a58b4303360664107811715521d0c35c444590ea028443043cd92c20284459436d84be0b24170888505c626dc1b689b91e72052c5a188ef0703291c0d08623037238aa1b6c3ab098a26aa171c2e10f990a5e14b8f71000d0a5e035819508a625b40b781ae832b08b42298471080612543a486c70e8e1cac0ca422d80d625b20d7c8a3014225320cac87712d600360a283bb1d8e0e5407e800c82db029c129818f1bc60c340f482b300ea06dc7a8404f81160db40ca400d879e0a5c3884007801a)) (q (ReplayFast.packedGroup 6 0x2fec04c8c3c802307ac247801102e901b644e88ab0cb22182008c1eb00d6003c00881af000e0b3420982e10e120b5c1ea80a1022610944e486131f1e01b471541af83d601ac166800f000e0f54094848f0e1202a4209841b01ee0b5c23880a10226250c2128c0f0daa371c4e486c30d521d1c0a183df0932008c1938edc802311bc0a482cd07aa06bc06e8007165e1c2405480e504f2097c1708d4103de0e442b1820f03e23e3c0088e8e84f3001c1ea848f0836104c094810101520d940a88c0f188a2f1c04cc095063202620d7c2ab02920b3420981af04be0b8400381ef0e1203dc13c8451115509e6054846f08e21254455874907761cac1e782f7071906be1ea8129091e104c20d8101196502be05b800680d701ac003408389f224b2035c083035e01ac0078475015e221413c89b9058e0a044d54279815e221422b82d7059a1d642098487137502be16b80a91356104c22887e101662b543e082291fe224bc4dd854d06ce26e204cc46d045202a43ec408380d607ac057406386b6120c32482cd051215bc2358ff120563ccc04c879b0086180c13c80630106007a0d7c06b03d622b4057cf39015e08a432687c70ad6090a0a5c45708a2219205ec45508a222e2057c2cb029502b62c58706814f02f41ce406b83d6003c79c82e7035e01ac00380b7137240d44d5816b0c021d241148dc91cc501ae05382cb091e01ac2368709015e1a5c05682df057a007426740af815e01aa0d7c2e7035e0a4c49789b706f226e2149c2d708ea24bc4db81e50826001c11f8229135611442908e0b0e8e04344c18dc30dea097c3b389bb0912083c14941af835e0b4a173c8ad035e0b9c155889b02da2292173c48f0d2e0b2c035870905bf11b40568b0501ba3b42169c2cb00d61c2423680ad0452192c6f887c6835f0b2c324846f035e01aa155c8b1047e227213fc46d0c920b4c0d7400f801e2532043c54d0451003e0f580071142003c4b0816b0e92372404380ab12b2329430088751cae11b43564087801e228423a827e801f001c235800f091e05d42358087059a192438488a112c63c74056895a810f021c209846b059a02a438480f70796386417b88a112b2256c23a84510a4239841b44087914225641558475010d0aae48989590cb221d2144c2cd0cd109fe4ac8961200e0a02127c13b026a31d210acbc902622eea104c45112d504863e18120822f045c76341fd891e10842098d3e83df11247a241eb87f2001a0ecc0ab0ae640fc3a241bd88d615ec1eb41598b1218aa0a5c46d035d04be09787c5055504be197833b067a2f82076cbef20220ca45f240c580f601dc00f40c381da39d200ad009002a31bc09b8bb0801b0034478404f81462aaa006c96f009e00341298159018626140c7814b05a2192412f82df15462d0c52381a10372190c0e186bd03b1030e740818f02de0b440de82e70eb633a406282250f5e19841ed87a504c604ba027c00d02b225bc4c2816f02960b7c02780c30d2905660ac8984837b3a04129818f05a237f433287fb12ee10c421c860316861a0433f851501f100b6271802c82b305640ba40c38ae2030c366415992de00340b688f0818707ac157857117fe063c05187a1160639240d081b91c7102e68068214816f02ac49e400f81560ba2006c931130a02e4323800f12de0b340068f330bfa15bc2358649135a06f40b780b7110e26d40a282c301fa117423b8ddf0e2a1cc41ab86cf02b20e4205cc00f12de0b340068759138102de55180b701aa030c1ae400d926226140f78289001e07bc0b7888712de268c00689c1136a28e43628dc30cde37bc2c4895d0186093c478400d8d0a04b41668ce90172166400641ef930a06f645781bd02e9078e16d86170ac106f6007896f025a270478e83631369061616181fc818b031479f400f801e26f20afc0c709061062007c931130a003c0de80c312de05bc44381850c920b3455181ed03de078c12f82c30aae07f411e85af02bd06f6007816f110e257421383d11345061620489a2801f003c49840cd8d8a1962007c98512de003c457817504be0b344e0814908de033416e85a91e3a26d434a86930c4e06f471540cd9382257411f81e50b1608244da89c112ba162c23d8b5f019a0612104c11316bd06be0568708801f24c44c281af115e25bc1d583cb001e25744da888705ae250c36986c70cb226b20d7c9a3001e221c213895d047223c2007c48912de097c17082cd029211bc0d785b1047216a40078605047506be4d682cd0292350412f864912ba08fc21787ef04fe08240d787aa885f22bc4ae82d703c6122417089b51286158436b86130df21a0c14985a50f2e3edc093441986b639a422683bd02390fe606283f887a311ac1e8440981860fe6245860a87af0b3437143d18c92122c0a5835b018a390422643cd81663b421e5c2cd090a11ac324835b07961e6c05e80c105e6007c769838d13ca011c2b1804904120f5c2f286830cb6407a1e5c4850c150eae24482e3818e3b62107c5630aea083a056c0a906b602b439c42878aea10620cdc2b504c60a1a05cc6850c6202e2096c42f0d0a066c096862305c50e86060801e8413169413f83db03d30f5c104417d83d23e0a0bdc17b02fa0a821c5c3bb07a10e0671f878706d10df6166838a86f7083c4f741a38c06068a1b6c6470776) (ReplayFast.packedGroup 6 0x29ac2b08085052a05520decec91d1d052e4e381b50295064e0c98582837725cc0ab88f4836b001c0b889be8357001c4df847f035610d47c68961136210cc0cd888b094205c445982d701fa06d44dc877d2092385c74c80b30ee604342c4861302c6271c36c847b0ce906d64d8844f0367158431b855e8357001c4df8171116606ac7548417136226e40f189891b42271a0d5c007137e129434489c71e3a11ec16d86331371066e0038173137d045608a89c68317001c4df84650ede0bdc234888b134e0c641848f5f19fa403401e819b126a024c61c8bad067e062a0cdc2110327094c47a418d82e222ca0c5cd4d1ebe30c20bec64d0c9e03e20bac4ed148905ae1518f58824313b40e98534821f0eb439340ef815628ba068c5fd0c6e289c31f8d9c819f155c45440bd8a3e23ca043c99b07f626c2031c47f0899010648a85550aa624fa008c5550aa624aa007c3fd021d001e031801102d611cc00382c7024225aa003c973017a05ac451801108ae001c007818d04c625b2008c01110ed00762fe81088023018c0438973002225d4068800f12d6102c00e86110081007600880d108da007416e8964810f018c1048063002203440b788a312ea063413f896c803b03bc00e80ce8083021c020416b802225d2050c74f07dd00460b5800f801e07ac003801111460b5c209820901421f841e6896c819f0b3c211824903ce1f7c067416b8756001a0b2c58904b9052e78e88b2802f371c6e180171081052604d83a081733d7c05c411f856a0bfa087c45b071502fe05f81b28213117475740ff897207a2065c0a3019503de0608ed081df0924137409b813605f2070c2e502c9033e0848106817712243cc401b803619ea054c3b30169027e04f819303f2305a04fccff0c5a34ea04cc559023d025616d82d712c50226300888280df09c410b406d821e26a2031c06300da192c00882e5166e001c05482690592079c12480ab0112032c10987cb0336007a036c00700c60b2400881e7149e018c0088249000e02ac32e82c903ce083400e828504261534036848f037a11d42098989041e2602036c0070022062c03181e7049202ac6f1889a80c7001c209806d012a05ac3a48dc908aa018c037801107ba24dc32b89b2812b018c036806f002202a41658099012a114481a87591365025607b8475092a1d1c3a487330e5602544c489c7136209544dc81131bbe18dc488409581ee0b2c0a486490eb23ccc127898b136617f4301826d05ba124c6ef82fd0516189c4dd406380da004416d806308aa05ac70587e1123a1d2408680b30c2637240548b2f0132027c07f801f019e249c4c086010bb5018e0368f1d00da01bc00880a902920b2c0318451206a26044d586491e66093c24982dd04be180c04a82fc80c7026407f8b2f05b619b40088e0b0fc2247408680b30c26027c00f80cf0176018c4c440cf85ba06ec2bc406d819e01b422a8473092a1d246e4818b113a0b1421588aa80db01b4037818b002222cc04c808901c202fc159406d80da033e0c588b500de0f74008406d831611cc0a584950e921b1c03640bb930626044c58451031902a60c58f3880df01bc00340958c4e38aa037c1ef002202241b2818b091e02ec0ba815105962cbc0548709056602fc0dd80cf049a03940378421082614e46c58bfb012a0cfc6cf406f891e0c64037841b0826025661e8c67012a2fea037c74f00dd033e0dd80bf091e03bc210841303fa30f46338d17019e06ec05f823507a601d428a81aa819f020429c8d9f0a0212b205dc1ef0316123c140841b082604a414b81ef0502104c247841b1706062c008808902ea0b2c38482b3017e02a4236823b017607b4172824f036a033a11dc0bf0c7507b6209889b08ea1edc24a87491b923e2205dc48f01de10840fe85391b3e226c471845111ce16fc3d988f6811307b405d835f013a02220cdc0bf033507be00883ab050d06d60548b2f025207bc03380e6819f052416682e5036a08ec15f860303da0ac40678806850f123c34a428184c6004213cc2f30061098e0638ed0849f12d425b8286841f180410741b380ea06cc037412f825e411a119c33f042b0c9c6b8420f88aa1a9c72b41f1849e0852057c0a5015d07be77a82b503da1e3418541c98a4e14b407c41b5856a098c1588232835f06d429381de81c30944166856f1e66181430181c90c8203842f385130341062e00384090021032e12481e705921aea05ec3d1000d02be01e838c80d720345e340238c96122463b4011802201ac00781eb0045026616587088047008c04c80071166115420087490e5602bc455857308aa100c23884dd0776218457780f71b6a3812057c89d058a11c414088aa8047001c166875900460b5c050894308a21b644d9878f1bdd008e45588b508a2032a008c06b001e07ac0088023015e226405088b310c2273445540af8806001c577903501ee028420088b311561d24395838a804702bc008c06b001e07ac0088023013340d40504023817a10043a48dc9116222740c588b2802307ac2478175002201ac1ea800f03d6026416b83d5091e1a5420d841308de0f5c166847101a2044c05089430e1202a42b184250daa371c07b8c3d0d261b0c35487470286008c27d83df0f62126204cc48f0d2a106c2098151055617bc06880dd01ca038c1b28b2f18ce)))) (q (q (q (ReplayFast.packedGroup 6 0x374c064c0e102da06ac08240af829600ac0038691010a029408a80f1031204640bd8157027204d409880af1f82162c3c586c71b9203246e980e102da04146f88f970452048a064cda701d6300a015c189022a03c4170800700561a5c59e80070d2e33c40a884070232021420d8153170218046d580c902da0b2c0828d410aaa15247b38da281933294070405980b20212015c115031204b40a1802b00b305bc0708ca502a500ae078825903120b8408a825f005602bc2d0805880570624657818901e20454096814302a2167c0da877903560414064802a836b087c0a541ab9e92054a02cc9f504aa3ea410c82a70576096412f85a1036227d41e9825500b208d40bf8f5682f7052c0528119022a055c5af858b015d05a6003869682cf154c1e2402b85c2165c311861d044a0e2434b4005858e197c1e287850ef200ac6e3817b02ce00140b4419b8ef60e7a0c9c2a51c29062e1de83db0c550036199818a800f001c006418d800e14920c5c007076d0626003898482c3001c3bb4159800e0ec20aac0070769054e00389ac82a3001c4da414b800e22ba0a1c007137d048e00389a28237001c4cb4119800e26f208ac00712dd0416003893081e3001c47840e1800e221a060c007075d02be003895c814b001c4e040a18c7a18e4082409d88f618ca048cc8719320c7c64740878d1233c2042c007137e063400389bf136202740b9888b08ba03f4042899b010e270c28f80a10d1e271c4c480910d8a054c47a89730116135c6dc825f148e258457f8f9d0b163a4c6d940918142271c04389c3131211ec048409d800e26fc04389c30142271c4d8893502e205cc459888b08f619644c486c50123370c52d81bb12c1021e00389bf010e129400389bf02e222cc47a8259136202144cd819b111603f44c4809d01221b1432c8973126a097c0ec8a47134e17f42064091800e26fc12c809d012226e44d880851336066c44580fd0142271c23e8dc71b86210405980a5081a182c4d340a584b217f43a08fb304be16245238a651cd217ac2f48361057102764d8819b1116117407e80a1138e1ca43988dc70d9e21040a980b30116039c03c809c8143001c4df8087012226e42528cf11311027600389bf012226e4042819b11160ddc04e4091800e26fc0c68007022611e404383f7010a266c4df8173094a222c04886d30daa1cac36186a9014226c41dd845d01fa0f3c190814281430fdc1ef83bb1361024630a8a010229021e0528091137202144d88087014102960038091137226fc0b8811311650286003819b111626fc23f8091137205c445980fd014202bc76480a514d60d6c08c89a6815f001c04889bf02e202140cd888b01fa0284459847f137202bc5458a8d18e62a3c08c89a708ca0d6c39c844d01e20bca057c00701fa22cc4df847f13723a3c0938a6d14d229ac079811907e6269a052c0c10739028666281bd192d027600389a7137e024404283090142266c4d882f9013a24d404984a51851028600389bf012226c4042899b05f2270c1d484ae813b02144d38309000e26fc0488085133626c417c815101fa028412b809b094a0272050c1070e82161c646409d813a26243a7825f11ea378c157828c813b15b404e8bff0d6a17b204ec9890c3e189c0ee4091800e26fc23e8085133605cc44580af1362103c07e809d0142269c17c8c271912024c0488107014a392479d83ec814b24d4042899b1362269c17c840f008a33940c488f50dc2094c26b86ff1a42153412283a904cd0286003809d137e02bc70d409d800e26fc0b9888b136203f4042899b081e117405781711166022c06f83950d8a1b2439680e1014a027405083b91e760f3c64b83331771028600389bf08fa284c4e389890c4a0282070c9b11116022c1ca86c90e5a03f4207845d134e0be464483cf1d9a0ee482440af9362001c4df8173111611f4042899b081e03f47d3818b006a046c0918a69192e303463c814b190203840fa900d1e7a0e0c1c38935015e0ef42b3862b1772143c119414b800e26fc0b9888b01fa02144cd840f08fa062c01a811b0246325c0728bb9064e3242091cdd1008e0dda08dc0df1ebe010c1c281c10f3613ac73a8c9f192e0cfc5dc40e1813e084449a4085800e26fc0b98007137e021420b847d0356038423284a702361a3c232841708fa129c17182310e1a0fc475d411b800e26fc042841701c211940b888b3021a052c4e389890236048c17989e50db5052e0ac8b5e81c3222c0708007134e26c407e89bf010a105c0d589c30822052c1328961084e24d404d81550e1a18944c44155800e02140d589bf082e10440a5898902361b6c3a780c5060a0d3a0a5c68f1945038600389bf010a105c070904919e60efc06c8e75069d038600389b10822041c4d389bf010a105c0d58ecd1c92030c03d804506aa035c2c1819309ce0b243ee4085800e26fc0a589b9036a22cc23c8113010a26c407081731116262422e80fd13de06cc3098295022d052e0da88b313723c744e340e1800e12944df4085800e26fc0c689b1000e26fc0b9888b137211e40a5848108ba03f404284a7131206cc14a82d71d8e25843628dc711ea0934070411981fa11741ff83bb08f2051c08c4085800e26e41ff888b022626fc23284a3134e332c07e845d07fe11e40b08129043227bc7248613192e) (ReplayFast.packedGroup 6 0x129402981ef016e05cc75580bf020e052205fc0b900ae07a400d8007083a177422182d1094a199c6fe85770aca039c23f809b02e63aac34986030f760e7c08e810b017e0fd403a818f1c9210dc13a414981220a7c4b883a90b21006e06c81ef019203640f780070292129400d834300b1006e0038149094a11fc00d851103fa19ec25f84c102e210740e4852882930524003847f01b202e402b81ef1d5607a4253834f0a8614e20a4c1fd000e11fc00d839b088614440c180b701b207bc0b981e905a205241a783eb00a6041c7ed82150cd60a7c100854d075210146b38bed0642099a0a4c01b000e07a416884a51ff5016602c80528037015c05c87f303fa001c06c814902e207bc23f8eab03d20b443c08531098e0f041a1834f094a1a4c00d81fe840722340f1888283ff25ac4b688a303c625d20fec0d9029202e402b865d03de001c23f81e905a219241cb80c9089a1fcc28783c10f01060e0c180d903d20b446fe85770aca001c75580b912e21a4c479818f14de149c0f54183800e036402b81ef094a060a0c6c131027204d45dc4183800e3aac05c80c9069e14e42a1897082df07a417881fc817f0a440b74057800e07a416880571bfa07bc06a80df042e001c0f48053017e0bc4109405781be015c003857703de085c06a80bf841e014a02bc0570aca07bc003817303d2037c06a8207020d015e105820303de07fc06f80d5017e0b440f4866700ae0b447ed826104e9015e003817105a207a4333847f094e159475586350d26015c20b821e80af17cc2fa80f50172153400182d10c921074094820900ad02fe0f4800701aa037c168866701363aac0c1818d0aca0b440f486670452001c0b885771d563f6c1cf80c90a6602fc7498181025207c205fc4cb025202fa114c1e9040f081c34941ff83de07fa109c4a5025d07fe0038577042608a4029841d01be03540ff4229800e085e06f8f028427085c109418d831a087e0ed80c8842f037c1a142158dce014a109c05301be0354107c4a503fd076e3ea8f9c80af015c0ed88d2841315dc2b280071d56066c720839f039217d407a812903021afc3fc4207873e143c06441ff825e07f6787839e83df02dc0f78577061d07e65f68139178907be1688007016e3ef426841d98012002c20f418d818a0d0a000c0c1031a1c8c0008446835f227449b81e31259050e03e81ae823709cc08d8c1303ee30b208dc1f503f233b2076c35301da014a066c171005503261a8814300a5029617c805380a607f40ec405392ce046c029899d06fa0b844be405392fa07f40ec80c9114e07bc06488a705b611ec08d80530d16266405286c51b8e370c7d588411f66296c338810d016616244aa8613163e23a2052c1fd10fe046c05289911326104423080531472259c1ca8929011602e427a84a501ae196c11b88e8814b0324453811b03fa21fc05b851b125203344c940538236032445381fd10fe264c029873f014a24a2029c11b0192229c4c9846703fa21fc0298755125219643628dc7108202cc4b383a501c1014e4c881fd10fe046c06488a708fa264c233899900a624a432c84270d8a255416e80c70b960d62029c11b03fa21fc06488a708fa07fc4c980fd08ba0fdc16d847b01721afc168895500a63c9452d858b0aca17f43c58d0308521cac0598967072a3bfc0d08371073e145c40a41ff8236119c253404f8172013a0fec173023507be78e899483db10cc21d413382663032048c09103da324c18d8c8a83db0c940f6416d82da331c65c831f197d07b61988c8483bb3e9c82841d990fe264c652899a83831a2c2c740ed81da07640e081dd17cd07ae0f08f6b03ad05b60b68331064a32da0f4c467000d018e232835b00c506f60de81e9108a24120f4c5550aa623120dec9a51192156448641ab8172096a099c1ab027a04cc5d541ab981204dc5d44151902221da05ec0bd190a324c19a8c90817b02f464f831d191502f619480bc825b0c1c80684ba80b3016417a8be306362faa078c12d0b6e16e42de8db0817b0c7c64440b9817205440784005858e06ac00240b981e207ac0f481bd02e2037412b8253049202e2056c8ab015a26ca05cc2d108ce23b4475889b08b203f47d181b308fe23bc0f68053094e07fc20b80b911d214e41d480bd0dd907b625287e683d703c40b9825310d107a612b825311e5001623d8647000905460b9825302a107760ec832517ed076607681c106760c8c5f441c1867e0cf410a41bd81e206ee06e878881e3094c07840ed81da40441a0832b1ad106d610c82908287050c39a854f040d06ae23d8a8083131dbc13e84f10d6d05ee089888482df107403f8fcf1e8639043eb829882db331c660831b1975055e7078f1082a321a44768ca50109052e4ac82d71155050e39a814306660c6c5f4414397c20c9c6a3412d9b6e36cc2e18d9682330b442b2871a822b10ac300877f020b1cb408440eb88ce1712070c4670b4d03260b8811a800b05142a98004813b105c04e40af8d16178a020c0411295029632c851b0d8901c62328f3080d701ac0a0813f175d016603882f5064e0ccc6a5402b8056001c02c402b8056001c348811501e2062405780e104b2052c0038085014a3eac5af86d30b1237242f4854d0fda0322070c0f1029600ac0038085014a062408a8113026205441cc86c50ef2)) (q (ReplayFast.packedGroup 6 0x1b1c3368051019a02e40f181af110628e4105899e801f0144105823d0172033444e805104a222840f2800f116a191c23b88ab07fe0eec45480cb08b22274430901d028a03f40c286c50d921cec396836b079d003e01580cd017222740b9886111561964364872d001e00740424051819e3c7406780510196033405c808510c222c444e87050ef2370c6f78266819f014406580cd0172033c04288610412045445540cf819602e40288085041219140898479028e00ac11e80cf111a21bc44184811e921de443486f50e6609341f0887510fa184c16b81e505c21a0c0b282a0819f032c05c8051010a08241ea80cd022a095412989b30e0a13e43bc899f1b8e250c1d5814a80a3032c06680b901d6014444688b5126e26cc23c81130586196408b86c90c6e0412028c02b00a2033406580e31e3a21844558263028a117407e88a105b20e0408182f706ae3802028c0cd019603ac13680b9047a014478e80cb019a033c4304051911a22d449b89b300a226a422e8557030a0a6c0d94263819a098a067c0cd0172227416180eb116a09b406788a9012609a2075c0eb019621f4170811910ed03ae137811308f200ac13882cd01d6046430485fd05aa250c369872b02122602138c68712ca18244f782c10c26045c4b5426f819a032c430801d819a02e444e88ab08ba03f482b88a30d9203ac396801c84d311dc06680b904d22272136c8b11e3a2712134c6f104cf2284131c24d113509862fe80e08417082c015425d84ba05ac0c48be284bb2fac0e18d4a819f227406788b084b7070c0cc8d5884af130425a822b0c1909564e189af022a26da129c92d022a24ba04cc0b9010a0044499855501322692127c1bb005509262528d82848f091c6ae8d8b03862fea123c2471aaa06645f14247818a014c5fa4245854638aa120c2410056128c25081db1b1635740b58d72848300ac232903a84770dcc61442379f363d1c29b82a3039e38aa119cc4d189603146274215842a348469881c317ad08a65fa81751add082e23f80e301ba082a110c1e5047e1232006c5c70019083e28285c1041d087e7128f2a8437309461981e11861068e0d180e0842f373406d4215842a06640628bd2842b2f540298d1e841f083c0fc421380b608340f740198a1a0062107ce6702a90836733815883cf329445540cb82e600aa026c25f059202e432e81e701963a7c16e804d0419082e78485d7145d003e07e800e84130b1c162886e840f13ac78742019b8e29440598788814f11fc05341ff8152027c0c0811a80e70c640394159863205620aac31902a907f618c8e5483f30c6418941ef86320c42060c3190181014e19b805283d70ce402941e1866a014a0edc41500a5070e199805283370cc40294199867a014a0c9c32d00a506461958052831f0ca40294189864e014a0c1c32500a50606191805282eb0c84029416f863e014a0b6c31d00a505ae18d805282af0cfc02941498676014a0a1c51f00a500061928000826717642ca412f849a050a006c029001904b6289817481ff131c07f412b83d21a4a08fc1e9062d04761f483c281c3038400340eb81d6001a08cc37d000d042e0f49054820711dc1b640f582fa0c02062c32f00a502fe06c8716817b0aac45040b7881e014a051c9710fe224ca04dc0ed0192105c183407f8f2614c203ac1f709be086c12086fd0df61d7c3a9822080d704fc0a08ecd176d01860c6806a803301842c640138032040a005c00b002601fa028c12b1119012e0fc8141207100b628980c8803704bc1aa8052802b07a400d80a30172005403a8079000e11fc0c882110cb6129c2bb811902e63aac0f5802d068a0782016c04b0192041c29381a0802b001c16880b90036028c03a8191041a0abc17582470232064c1088079016e05c40f48667094a026c0968189005a0054208840712f50056003801b014601d416881e90cce129404d8079017202dc0b8819104220464123820d055e0bac0968015005b0d4c0e487f90bf63a74573401583d20b4405b809b025a0c6405c801b014601d40c882110326062402380070cce129403c817102e6086400a8151177204cc6508c7318f20144016409b800e006c051807505a202e40c8820d00f205cc0258b03020d01d603a80b90036028c168809b0092011c106830d11a501d6469801b00120b4403a8fef0172001c0518eab033208340c988dd02ae070a04dc0c9003602e440188d280eb028c05c80cb1bca079c7ec83c880af0ea4029401b800e3aac05c81ef00ae006c073807500fa026c05e84b5017d02f6003847f013607a425380b900ae006c073807500fa07bc75582d1017a19ac2bb80bf83360d3205ec65d05a2192432d821102d6047c27b8f690c06127204dc0b900ae006c073807500fa026c062800702e205cc75581e905a2129420b8dfd0cce39041cf8565021602f431a86930bea041c7b480f5041a04a40f381811d22070a05ec0b900ae006c0738075000e05c403e8417073e16ac29440758036001c75581e905a201d40b781db0ccd01d6003817300ae02e403a8e49017a11fc05f81e9094e07bc2a18151012302440294075813602e402b801b01ce02f403a801f000e11fc0f480bf094e05cc2a1810712ca390478540bd800e02fc02980570172006c07381ef02e601fc1488ec902da04c405e40bf800e) (ReplayFast.packedGroup 6 0x1c401541cb9bfe00aa0e2cf2d00550706100802a814f029c01541bb843e00aa057c0af005506e61bd802a835f3cac01541ad83b200aa0d5c1ed005506860e0802a80c7018c015409d813a00aa0c8c2ed0055062e1a1802a830b0f1c0154175895e00aa0b9c377005505c6268802a82d31e2401541659d5200aa0afc51b0055054e291802a829727540154147946200aa0a2ca2f0055050e743802a826f11f40154133882e00aa091c47f00550456345802a820b1a240154103890200aa078c687005503be253802a81d7128c01540e5894200aa071c49f00550376232802a81a308ac00a87e2819f00ac3b5854106f502ee7c9867a815b300c2e08bf4815708c401540a98a0a022a052cdd9028236ea051c28f0146389c5e440a3827a04dc63a40a1894a00aa04fce1b0055026e01584a501d9001e29c80070a6102660338ce0808b075c0ef80451f8d022e10681f8802f054c00b80d50f11005e0a981711156005c4d5808b011f3c744d9408b82a605c423289e502e6220c04582251301005e007815308ca3b4c2a6800306b6005c2f083bd0175005e007815308ca3b4c2a6800302e6220c0b888ab13660b6c283809d1362198c01a8015135e005c4968959028608fc056408b811e0264045895902a6003c34389b10902192c45580ab108603bc4f2865d070e140c3698a01031626aa045c09912b2054c34489af0d0e26c449682210116024c4cf8ed3095602ea04cc1530d0e26c47b883ab125a13e44cf408f8946054a03fc199030203145ed40738a72001c6f6400585b60012038c46506920d2c25380df087a3802037c1cf011d014602880c503c234ca028cd1f0292348a020c2fb1189007601380728023004400e8d7502d6363200ec19b02de35aa008cd5f1a92060c6a840078a5613a427384ed00a2001c00e802b09d601c479680b51b2a07dc008401d800e014469b81d500a213ac003852d013d001e05084a5000d004600780850146154c00887f112d1001e00380a109d2139c037805109da13ac295852d016a01c4067809900fe0074007821503ee24ac02080a50c7e353200ec01d1b050266038806f03aa034404c80df015102664958099013503466a88d8302da35aa067c0cf03aa037c3f940cf80a213ac2968086814314ac0b44007800e014427384e90a561a546c8863f0491001e2968ec3035a139c0038051014213a4296810b09a20a9c0078965062a04cc0ed85bb1a61001e29580070d1902e61ba80b783f624aa03fc07f1aa5028629584e709d225c4085868e813f08a46aa4099816e0102043c0871a9a2f740c88d42810f021c02981751acd021e5f2816d17d901fe5f980531b0d01be3438f2c80a314ac296805100de269403f80a5135d01fe028852b0a5a01bc4d284eb010e026403f80df048d01fe06f807e813313ac27381db01ad01fe015807f0131021e29684eb0056021c0e784a504b9021e028852b0a5a01bc4d2800f005613b427584e703ae037c252823b010d026e06f80d6813300ac25281db17bd021e6a48d65030212946ac407f8312066412e84a51a8901be27384eb00af01c401540518056139c02884eb00e10146296805702460144328852d00ae05cc24b405180a2001c04240518a5a015c27684eb09ce13a4007807100de021400a8f2d03b624ac2528051013d01be27384eb00e214b402b84ed09d2171c0078085002a3cb40ed892b094a027c12d80df17f1014600784a501be085200ec14117e1005e4f2815e801f005c05c802b003a09340078971122e25341278969084e05cc43b400f803a093400b8051049e003c4db895b017224bc01589a1084e05cc4424051803a093400b8051129e02e44938987005605cc43e8427049e25fa028c0e5002e0074037802b082e0144151825f03ba0b841268e891b960324287807e80df005c00e805105c2093406e83a680a3097c015805100de38e471583e702e6021c34780e51e9e11f425380c3069e0902043c0e5059a0f9c07681d1206e09d46f680c3069d01be028825f049a02e401581b9039607140e68173010e021432482cd04ee09d40d0806f1d121e5c73a84a5003501be3248dff0ac61514511806f0aa22e445078b2b082e07aa043c6510d1e021c32880cd017200ac0dd8583013203c46d888b1138a028444440878056372c0dd809a80a3097c12680b90056189467887ef02320a2c04281a71b820734028817310de32944964051810a1624066802b047a0b1402888b112be0b5c0f282230dee372421589ae80a30b1411e855500a21da46e48655094a0342028c5890b9a050c20b8352803b005c00781ab11ba234c47782dd04be007431282270fdd007646988dd002e06ac47b825f05ba02e446080cd113600ac4768b590d8a19640b98868802f003c06680b90056096446e88d311de226c460808711ee00743458085041623ac7cb80170ef1007612c802b11da02e44608251119a079411e820b02e623ac4348185194a15346ff8084801f007406580cf001e0144128802b0172038c34480dd0dd1038e0718936819f014410580ce81c7044c04a89b3111a08b454340cf803a0fdc007805104a202e40158173022611e407182d714021b4c363806d0d12384c3098ee1019d038e43a891312c6256416181170d122e12067c883125a28e44cf401d8196003c0898fab0da6))) (q (q (ReplayFast.packedGroup 6 0xd1466684ff0f623322084ccc919860d14666804702120d946618055068a333427f808b199104263b7830f195613c434e85c319a104060078cb480e308b47d5403b826e04cc0a540398c520422008c03b007201e400888dd11a601c41228f4681cf228c089896c81c705ec43040198032388a057c0af010a032c0f38860817b056c79d40b7858e270a059c101130502c60b480dd20b502360a6827880ff048c75b8177019101ae1a7807e80c30ef420e405d883a006a022c0b7185205ac617403f9b2a35ec0b58d64802700fc00a8f1703d2004c2ec850f024201740b2403f802a3c5c0f480130bb237f415182a5038a143c090806b009e14dc30685f119fa01640e7828b12c9004e2878007002a3c5c009807d1c5e042c46940138a1e001c01f813300c2011400940618a1e001c3bd84eb0315004e046850f000e00fc09980cd02a6032c00780150b12075c00980e7016608bc083818d097a02f404a8b5f02c61b4c363806c802704cc06580d50026018405881b1074d02c67e88e9d1dbe0492046c1e90a1e001c01f8133019a04dc065800f002a3c5c324810b023e0b34717854703ae1e6c04680911fa206547a3812500c102367188f471446062a01fc50f000e005478b81e9007e042c08f82cd039638bc2a3807d011a028407182b704ea288c1a7408d83960284022c76f069d00fe007850f000e005478b8027019a00fc04684ed025a067c0d2804503bd00fe00a8f170a1e04fc0034013807e004c058413f804e03340a9800f11a6259403e81d703623a440db8123019607a40838fb100c205c409382a901e63fa209ecf3b1d3104ee6e38dc312863ecc4dd401d803a3402082c1050b3e06440078f6511b904e628981bf0a6e092c3f941218346072a06bcd6f1aee066c6a5409981ae026208dccc90336333204dc36101f10266050809a8123003c073408783ba330a027c137026603ba026c1230735012e1c1900c8023004476580a10081004606480cd023606d41f180e50142035c0da800b1c3e0a4438080d9019602441028cf1026e003c0bc8037073e3fa40258673009a16bc0958583037a0042025c39f007602d402580370132021c75c85b31b9603443068011009e06f2043c5b5010e363a08dc0dd052200dc70c40d78142035c0b5819b1aed026e0ba809b1b1d01060908041023606245fe41219b1e35bc0c98bf48237060c02040d782ea03166a581831ac1012e007804b03b605ac0cd8d2a816f0dcc05b409b82de35ba043c00f186e20540c34071829e071c289823680d707a408a87a880bb1074013c05d00e201ac4b880a1001e009c5ec85c717e9009e06581070142009c2e387ce804f032c08380a1001e04ec641401d804e156c36f801c80d7003c035407180e2032c083407181420174600813b194d01ae0508ff311a5017603e88d280a717240cb4051868e00f2025c00f03b234ca020cd7702ae2faa00dc041003600f601e805d01be05ca020c01b01da13ac183801b01da02ac1038146805b003c1e487f8803700b400d8087001e01fc06f80d9180a08cc62b8c6106e2027c4d285c718ce026c632402d805a006c03f80d918b605b462a402d80fe06040628519003700b402081eb0082006c0168051010e07b40758e19013607440254041810e0104003404b81ae2692020c0b30fa9006e059804b0faa012c016800f1a623534043807f0036048405a80411acd012e00d802d001e01fc0d380b3039901061358020805b02cc007802d01ce01040628199009604fc5d9404b9d9a04e45e04041801e039c0208ecd009501063fb8053027a321a016c02d008201ac007813f18fd01ae0358071005a010409f801b1936142c77980df181501c6043807280d70104016813f031d01060168139008232e40b68cbe808300e408d402d818a060401680390272046c65b402d8302031409f8c84803702cc020801b005a01ac06280cb00e204fc63d40718072392409c8cac80d700b4065813f18fa00e47248139196100b60168d0700a62f42016c0c503322f3200dc08700d600b400d406b80d60524062808703c201c409f8c8a83c300e403381391976046e0658e4880d701ac08d80cb027e063c09c803903ee07847248cc683ef00e47248cb8831f321c0f08c988237021c038c513000d01ae00780e700d6012a016c02d000d0106043800f031e01fc0208d0919f6144c0e780670a6a1b0401b87f3071e035c0ff892a808301c403f800f031e021c0b58d0f19f6144c0e780670a6a1b0401b87f3071e046c020407180fe003c0c780871a9a344c67d8513039e019c03885350d8200dc1d987f3071e0102033c0670745021e0c7808700fd07b606f807e80a3003c028819b1a4107ae6cf8d5d0336362a0f2c50f000d077e10c806083bb32f40b58cc883b7347c69181831a390766693816f1a3d026e04d84e70bbe038c75b8581002a15f20e6c0df043636046988c6109fa344a0ddc27b11a5026e050818f0f3a026a0c7c18f0399021e06c81ba80ff021c03f808703b22f7c0b58be683b3021c0c481c31a8907563f2904881b7036c6e6839283a317242e38d98831f07440a4818e83a307440c080c51a8d07466a7816d1ad1063e0e6818f03c2350a028c0511a7107360e68d4d1a8a060c6ab41cd839a359c0b78d80839b05ac0cd8d7080e302d40b58cea8057) (ReplayFast.packedGroup 6 0x11740f181b312ea0254097812a8053005400d80cd115a24bc4d580711375009600880a1002a006c0668025115a24bc4d589bb0cb2057c3624025802a006c06681131156227416180e704c200e2008c0a10162158c2ba80cd037204a40598010803702c406580cd10c2006c2ba85631106009444280290142078c44681b910f900a606580cd10c2054c10140258196006c0668861001204cc0a9888d00470b6c04e401b81960334430800900360414010c88d05b63c7404e88848037032c01080b10012222401180250266220c2088029005613bc00d86068057002409980b10196003c69e80ff1b0e17242e08d9b10d236942a081c88053032c0a881070b0e3282012c0cb1106032c44280cd10c2008404280b10a9a39ec0e087788047032c066886101ba0024446868f1e3a013c4424021810a032c044401f8196222200dc00f01621534001864d077a018a005c019001601a40b4400b803205a400580cd024e03cc0078019011a03b406e80d5004602ac0168ed2801701ac00480190606002c74c8efd01e603dc053801e803301ac004802b019a0024012800900163a6403583bd03563bf40668029004203b427580190a5e006c36d80130d1d0066076806b0ede0064009804c8033337c0dd400b801603ac00e400b801600bc00c83e9026e01a4076806b09d600243ba817d019a10b422687911d3a187c04d401980320022017c00b001201ac015c09100861e42005c16901da01ac27580090eea05f408e800f00d2002a014c1291e2603cc74c402584321e42010c04702fe032c09e401b801202ac0268efd003306b43c8401181420002004c01b0142001c02c80090036028400380408017023403140099f0e33f40a28f87001e38ec004803100360394050841d009600d41f2800a801b02240424007814a0044012800d00b6001c1a580111b1e13fc1a38d5516e601ec03b807d01be00cc61b401181be00ac0068007068e04cc1a58077001e033406c8127002203a402d80191ac230fc0178371010200a4010815880570364006800100be001c1a3834b00f601dc03e800f01be00c40158d8f1aaa318c61b84ff006700cc1b283751b2a00dc38c81f8806f363c0078d370dde1a943ae8fbb1a2a02d427987630a2e17ac0684033810200bc26c800f1a6e07f4385870f1c061a9448d80971f7607cc6ca8faf016900ae02f800f002200646b08c3f005e0dc404082130052056408880218962043a00cc00f09fe05841418028802331a46288c0700a63162006c007068e0d2c0078d6f1a5e352c6bb805301be30ba003c41d0016003417b802102d6035c1f38011000e019c688400780160f9c0088021001a05ac17b80d71eee33bc0658d7f000e16d40078d2f003235f42e9803f06de01d406c8c5e80230044005401982d6002c7bb8cef1c92036c64a4007801e05ac69782f701ae002c003853903ca13ec28980791afa3444724821d0352085c64a400d8042003402880c4801b002c0328035003203ec0068a168033002c6a5841d07aa0f9c00880670032342a010c02100a23552010c00b1ade003c69b802b02de363c7bb80b501be30dc0128d6f02de363c17b81f506ea008401f8d1509ce01ba015c00b1ade05bc6c78f77016a1394375800f1a6e07d421f802581b2318a00ec01d028200ca00ec0ed00d613ac00d800f17f6362c6b98d3f00aa083c6d3802b1b4600740248024803b003c69f8bfb003a006a019c0ed00d613ac0078bf517b22fac01980370036000402f83d902aa399c0f7403780d6032c0618f4e8057174c015403397ea16d405685c7180200ae0b281e901ba134a012c14302c9002e02e802b004a0004065803301ae003c6978d6f1a96006c06f80d9185e317c1b88131192a053c3ca8d11001612a40e98cee8067006c01580250132037c06c8033073e174c1c7803f007a073c0e38139006e30dc6aa80b9016900f600785e90a1e00f427681d30a6d00f601f838f001e084401b8c631a2a02d469b86e51aa900de0b5804519cd00ce01280d90056006c04c807303ca3a92015c03d004b009428e8040804b00945fe802b17ea33f412e402b804a2ff400d8a0f17ea00d412e800d89d60032012c13500010036055806303ca018412140019992000465e802b001a000465e8033004a03b46618ccd001e036465a8161188d00ce019802b0002003465e402b800232f4015803709d6330c0c08189199639745e44037805600ce6668183198500ae0008cbd004a051a014c05b0115000600082f7010d000600080dd06ca00cc17b8a9f154200ac5e48029198600dc669850f0246015c1ad806309ce3adc07c80f50be6335c66a850909c2294c38981fc806f01540008365015100ae000802b0067000403f8037006501fe17b809e806f01fc66640338002028c01b8ccd09b2046c54f8aa106ca03043918dfb03fa00cc63a80bd00c5028e08d8ccd1792028c01483651c9a3bc4060400181460004052c0d9035d028e00080a4801b000409180ef142e13ac0518142800300040068bc902ae070c6668cfd197900360008cc3010e060c50b8ccc8003009465e800d06963334661807f00020dc4608800f196a05840698c4680ff1724080400d804a04040648bc91986015465e800d041e33446698f370a5e004c03f40a3808e028a012c3471792042463a80251986)) (q (ReplayFast.packedGroup 5 0x4544978a390d8a04ec2c485eb0a5e23ba003c0171e3a00141778002800b00040048133034202140018105194a008c4d940038012000408280170196223478e80231109000600280cb002e00240108005019621dc0028011019622040058017019a001c44280e3003211e4042845f0aa6000c0508883001a000432981290ef22c3c399829c8007032c002887d000e032c0028011110a101c00788810016006404285530006117c325801705c2097c0098dd510ea28043698dc90112194a009c0050022032c440800b010a154c007886f0b0634ec11f8869047221d2003c265000d002e00f8005802e00440048005134a002c4e28013126613e451c80850d8a07a407881851b8e013c4af8a01136d004e002800b138a00547b880b7000e0952005c005002e008c78e89b6800b005c00880cb002600540428ca5001626cc0028496801700440098015010a329400b80cb1ee2001c4d58959092e06745004007801204cc00d80070fce036400581d515cd001e003801c80270024009802703d20064078804e804f021465280830022032c24b4013802e00440658013010a205c6528005133d004e00b8011001e004c0138f1d1306268449784271472256c3628dc71b860ab40d888ee804f005c012c9bb005226ca009c0110196008c49b806d0d961c7c4d480090266048c00884610aae109c0498963018e13541ce801306ae0dfc1a64023802e008c004401b801209940998cf10c4a1b6c3f38efd097202fa00cc103002203340f4801501e2095c00c81290036072c09585410175006e00380cb020e07c200cc0f1000e00240a9810300221dac17080130232009c06784f10191005e00b801b019a22ac00488b1015e04cc0508ca5115a021400a88a3113a038416185fd0071005e06688ab0022006c07e80cb001222a40b38085002a227480e84270d8a1b2420888a11b861b0c0c280c7002e22b40998cf3021a3bdc00c401b819603344304017819a004445480cb10c2109c45080c7116a003c452866f0b1208d40d8889a80230044042801b016215343f68783093627e400b4011819a00ac452802b016215bc00880090266054c01d8ef90ac603342fd8025113500ae0048011004602c42b78011001204cc0a9803b1df2158c4c585fb11ee009603e81c901d9004600a801b0022054c012892f1356196436289bb019a057c45640258022054c00d8025011e00a623c811301fa11740d98295007218dc08b402582a6005400d80cd1156227445a86590d8a370c33785890155004600880cd0142005400d80250052057401588ab113a22d416184770c2e045a015c08f0162158c00d800901fa) (ReplayFast.packedGroup 1 0x600240008105002e00140128005000600240008105002e004400782db1e3a26840038085002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27546 : (runProg 6 (evenMask 217) (s27546,get4 s27546 0) p27546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h96 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s27546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4426 u26 26) u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,Z6010,Z1128,Z1128⟩,⟨(R u60 Z2248 60),(R Z6877 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5139 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,Z6246,Z1400,Z1400⟩,⟨(R u109 Z2411 109),Z7231,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3261⟩,⟨⟨Z502,(R Z5384 u20 20),Z502,Z502⟩,⟨Z1737,Z6488,Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R Z7551 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5656 u27 27) u32 32) u96 96) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1950,(R Z6650 u64 64),Z1950,Z1950⟩,⟨Z2783,(R Z7797 u104 104),Z2783,Z2783⟩,Z3877⟩⟩,⟨⟨⟨Z35,(R (R (R Z4528 u32 32) u96 96) u106 106),Z35,Z35⟩,⟨Z1167,Z6056,Z1167,Z1167⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6975,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3042⟩,⟨⟨(R u72 Z284 72),(R (R Z5224 u32 32) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1483 29),(R Z6292 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2474 80),Z7275,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3321⟩,⟨⟨Z557,(R Z5439 u26 26),Z557,Z557⟩,⟨Z1822,Z6552,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z7645,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3689⟩,⟨⟨Z932,(R (R Z5719 u32 32) u96 96),Z932,Z932⟩,⟨(R (R u103 Z2027 103) u104 104),Z6696,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,Z7825,Z2822,Z2822⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4556,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6096,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2321 109),Z7029,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R (R Z5316 u20 20) u32 32) u96 96),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1500,(R Z6414 u99 99),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z7364 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5476,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1838,(R Z6580 u99 99),Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z7680,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3738⟩,⟨⟨Z986,(R (R Z5746 u32 32) u96 96),Z986,Z986⟩,⟨(R u109 Z2128 109),Z6769,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2850,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5062 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R Z6198 u99 99),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2338 45),(R Z7145 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3201⟩,⟨⟨(R u72 Z391 72),(R (R Z5354 u20 20) u27 27),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1592 93),Z6456,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z7522 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩,⟨⟨Z724,(R (R Z5540 u32 32) u96 96),Z724,Z724⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6604 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R Z7758 u64 64),Z2764,Z2764⟩,Z3813⟩,⟨⟨(R Z1041 u92 92),Z5978,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2212,Z6842,Z2212,Z2212⟩,Z2879,(R Z4319 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4471 u27 27) u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z6018,Z1139,Z1139⟩,⟨Z2253,Z6901,Z2253,Z2253⟩,(R Z2994 u124 124)⟩,⟨⟨Z244,(R (R Z5144 u32 32) u96 96),Z244,Z244⟩,⟨(R Z1407 u92 92),(R Z6260 u99 99),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7250,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3298⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5399 u20 20) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),(R Z6534 u99 99),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2589 49),Z7590,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R (R Z5661 u27 27) u32 32) u96 96),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1969,Z6658,Z1969,Z1969⟩,⟨Z2787,(R Z7801 u104 104),Z2787,Z2787⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4535 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1183,(R Z6068 u99 99),Z1183,Z1183⟩,⟨(R u45 Z2302 45),(R Z7000 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u72 Z288 72),(R (R Z5259 u32 32) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1487 93),(R Z6366 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R Z7312 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3333⟩,⟨⟨(R Z561 u76 76),(R (R Z5454 u32 32) u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1826,Z6564,Z1826,Z1826⟩,⟨Z2666,(R Z7653 u99 99),Z2666,Z2666⟩,Z3707⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5724 u32 32) u96 96),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z2042,Z6714,Z2042,Z2042⟩,⟨(R u103 Z2829 103),Z7830,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4588,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1230 72),(R Z6136 u99 99),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2325 109),(R Z7087 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u103 Z341 103),(R Z5323 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1531 93),Z6422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5490 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1860,(R Z6587 u99 99),Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z7736 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩,⟨⟨Z1019,Z5757,Z1019,Z1019⟩,⟨Z2152,(R Z6778 u64 64),Z2152,Z2152⟩,Z2859,(R (R (R Z4272 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5077 u20 20) u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,Z6206,Z1341,Z1341⟩,⟨(R u109 Z2359 109),(R Z7162 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3208⟩,⟨⟨Z406,(R (R (R Z5363 u20 20) u32 32) u96 96),Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6464 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7531 u99 99) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5599 u26 26) u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1928,(R Z6612 u104 104),Z1928,Z1928⟩,⟨Z2771,(R (R Z7770 u99 99) u104 104),Z2771,Z2771⟩,Z3827⟩,⟨⟨(R u93 Z1076 93),Z5990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2231,(R Z6850 u99 99),Z2231,Z2231⟩,(R Z2890 u104 104),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4512 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,(R Z6028 u64 64),Z1144,Z1144⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6931 u64 64),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z265,(R Z5158 u106 106),Z265,Z265⟩,⟨(R Z1411 u92 92),Z6272,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2456 u64 64),(R Z7258 u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u12 Z516 12),(R Z5418 u26 26),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1787 u39 39),(R Z6540 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z7604 u64 64) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨Z921,(R (R Z5708 u32 32) u96 96),Z921,Z921⟩,⟨(R Z1974 u104 104),(R Z6670 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7809 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4540 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1195,Z6078,Z1195,Z1195⟩,⟨(R u109 Z2313 109),(R Z7009 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z298,(R (R Z5264 u32 32) u96 96),Z298,Z298⟩,⟨(R u93 Z1491 93),Z6380,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),(R Z7324 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3351⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5459 u32 32) u96 96),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1830,(R (R Z6571 u99 99) u104 104),Z1830,Z1830⟩,⟨(R Z2675 u124 124),(R Z7660 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3715⟩,⟨⟨Z967,(R (R (R Z5736 u32 32) u96 96) u106 106),Z967,Z967⟩,⟨(R (R Z2052 u8 8) u39 39),Z6752,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z7836 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4608,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u72 Z1237 72),Z6154,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u45 Z2330 45),(R Z7117 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩,⟨⟨(R u103 Z346 103),(R Z5338 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1535 93),Z6430,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R Z7391 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨Z671,(R Z5526 u27 27),Z671,Z671⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6592 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2742,(R Z7743 u104 104),Z2742,Z2742⟩,Z3763⟩,⟨⟨Z1028,(R Z5801 u106 106),Z1028,Z1028⟩,⟨Z2159,(R Z6810 u104 104),Z2159,Z2159⟩,(R Z2866 u64 64),(R Z4277 u20 20)⟩⟩,⟨⟨⟨Z141,Z5092,Z141,Z141⟩,⟨Z1352,Z6212,Z1352,Z1352⟩,⟨(R u45 Z2383 45),(R Z7180 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5368 u20 20) u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6472,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7539 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3527⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5604 u26 26) u32 32) u96 96),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1937,(R Z6624 u104 104),Z1937,Z1937⟩,⟨Z2775,(R Z7776 u99 99),Z2775,Z2775⟩,Z3858⟩,⟨⟨Z1091,(R Z5995 u99 99),Z1091,Z1091⟩,⟨(R Z2239 u99 99),(R Z6858 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u113 Z2921 113),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4518 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z6046,Z1148,Z1148⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6958 u64 64),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u72 Z275 72),(R Z5176 u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1473 29),Z6280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7266 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3317⟩,⟨⟨Z551,(R Z5433 u26 26),Z551,Z551⟩,⟨Z1818,Z6544,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z7625,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3651⟩,⟨⟨Z926,(R (R Z5713 u32 32) u96 96),Z926,Z926⟩,⟨(R u103 Z2023 103),Z6682,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2818,Z7818,Z2818,Z2818⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4550 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,Z6086,Z1199,Z1199⟩,⟨(R u109 Z2317 109),Z7016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u72 Z328 72),(R Z5296 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1495 93),(R Z6400 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7354 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5464,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1834,(R Z6575 u99 99),Z1834,Z1834⟩,⟨(R Z2679 u124 124),Z7667,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3724⟩,⟨⟨Z971,(R (R Z5741 u32 32) u96 96),Z971,Z971⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨Z2843,Z7846,Z2843,Z2843⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4692,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z1246 72),Z6178,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 Z2334 45),(R Z7136 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5345 u20 20) u26 26) u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1568 29),Z6440,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R Z7493 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨Z696,(R (R (R Z5535 u32 32) u96 96) u106 106),Z696,Z696⟩,⟨(R u45 Z1880 45),(R (R Z6598 u64 64) u99 99),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2754,Z7749,Z2754,Z2754⟩,Z3794⟩,⟨⟨(R Z1037 u92 92),Z5958,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2198,(R Z6828 u64 64),Z2198,Z2198⟩,Z2871,(R (R Z4288 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5118 u26 26),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1356 u92 92),Z6220,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2395 45),Z7208,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3246⟩,⟨⟨(R u12 Z460 12),(R Z5373 u20 20),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1723,Z6480,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z7543 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5618 u26 26) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1946,Z6636,Z1946,Z1946⟩,⟨Z2779,(R Z7789 u99 99),Z2779,Z2779⟩,Z3873⟩,⟨⟨Z1111,Z6002,Z1111,Z1111⟩,⟨Z2243,Z6864,Z2243,Z2243⟩,(R u113 Z2934 113),(R (R Z4380 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4427 u26 26) u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1131,Z6012,Z1131,Z1131⟩,⟨(R u12 Z2249 12),(R Z6880 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2979⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1402,Z6248,Z1402,Z1402⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7237 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3263⟩,⟨⟨(R Z506 u76 76),(R Z5386 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1751,(R Z6490 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2586 49),Z7559,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5657 u27 27) u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,(R Z6652 u64 64),Z1956,Z1956⟩,⟨Z2784,(R Z7798 u104 104),Z2784,Z2784⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4531 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1170,Z6062,Z1170,Z1170⟩,⟨(R u45 Z2297 45),(R Z6981 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3043⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5236 u26 26) u32 32) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1484 93),Z6350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),(R Z7277 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3327⟩,⟨⟨Z558,(R Z5441 u26 26),Z558,Z558⟩,⟨Z1823,Z6554,Z1823,Z1823⟩,⟨Z2660,Z7646,Z2660,Z2660⟩,Z3690⟩,⟨⟨Z933,(R (R Z5720 u32 32) u96 96),Z933,Z933⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6704,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z7826 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4564 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z6114,(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2322 109),(R Z7030 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u72 Z334 72),(R Z5317 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1508 29),(R Z6416 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R Z7369 u64 64) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3434⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5477,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1839,(R Z6582 u99 99),Z1839,Z1839⟩,⟨(R u113 Z2713 113),(R (R Z7733 u99 99) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3739⟩,⟨⟨Z988,(R (R Z5748 u32 32) u96 96),Z988,Z988⟩,⟨(R Z2133 u106 106),(R Z6770 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2852,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5064,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R Z6200 u99 99),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2339 45),(R (R Z7151 u64 64) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3205⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R (R Z5356 u20 20) u27 27) u106 106),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1593 93),(R Z6458 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z7523 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨(R Z745 u16 16),(R (R Z5541 u32 32) u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6606 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z7761,Z2768,Z2768⟩,Z3816⟩,⟨⟨Z1042,Z5980,Z1042,Z1042⟩,⟨Z2219,(R Z6847 u64 64),Z2219,Z2219⟩,Z2881,(R (R Z4326 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4472 u27 27) u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,Z6020,Z1140,Z1140⟩,⟨(R u12 Z2255 12),(R Z6909 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z247,(R (R Z5146 u32 32) u96 96),Z247,Z247⟩,⟨(R Z1408 u92 92),Z6266,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7251,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3304⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5401 u20 20) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1761,(R Z6535 u99 99),Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R Z7596 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5662 u27 27) u32 32) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1971 u104 104),Z6660,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2796,(R (R Z7802 u64 64) u104 104),Z2796,Z2796⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4536 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1184,(R Z6070 u104 104),Z1184,Z1184⟩,⟨(R u45 Z2303 45),(R Z7002 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1488 93),(R Z6368 u99 99),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R Z7319 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3335⟩,⟨⟨(R Z562 u76 76),(R (R Z5455 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1827,(R Z6566 u64 64),Z1827,Z1827⟩,⟨Z2667,(R Z7654 u99 99),Z2667,Z2667⟩,Z3708⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5732 u32 32) u96 96) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2044,Z6715,Z2044,Z2044⟩,⟨(R u103 Z2830 103),(R Z7831 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4200⟩⟩,⟨⟨⟨Z87,(R Z4595 u106 106),Z87,Z87⟩,⟨Z1231,(R Z6140 u104 104),Z1231,Z1231⟩,⟨(R u109 Z2326 109),Z7108,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u103 Z342 103),(R Z5325 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1532 93),Z6424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z7382 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5492 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1864,(R Z6588 u99 99),Z1864,Z1864⟩,⟨Z2731,(R (R Z7740 u64 64) u99 99),Z2731,Z2731⟩,Z3760⟩,⟨⟨Z1021,(R Z5796 u106 106),Z1021,Z1021⟩,⟨Z2156,(R Z6798 u104 104),Z2156,Z2156⟩,(R Z2861 u64 64),(R Z4273 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5079 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,Z6207,Z1342,Z1342⟩,⟨(R u109 Z2363 109),Z7165,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3209⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5364 u20 20) u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6466,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7532 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z5601 u26 26) u32 32) u96 96) u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1930,(R Z6614 u104 104),Z1930,Z1930⟩,⟨Z2772,(R (R Z7771 u99 99) u104 104),Z2772,Z2772⟩,Z3829⟩,⟨⟨(R u93 Z1077 93),Z5992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2236 u99 99),(R (R Z6855 u64 64) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z2891 u104 104),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4514 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,Z6034,Z1145,Z1145⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6950 u99 99),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z2999⟩,⟨⟨Z267,Z5159,Z267,Z267⟩,⟨Z1412,Z6274,Z1412,Z1412⟩,⟨(R Z2457 u16 16),(R Z7259 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u12 Z519 12),(R (R Z5420 u32 32) u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1788 u39 39),Z6541,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R Z7605 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩,⟨⟨Z923,(R (R (R Z5710 u32 32) u96 96) u106 106),Z923,Z923⟩,⟨Z1975,(R Z6672 u64 64),Z1975,Z1975⟩,⟨Z2815,(R Z7810 u104 104),Z2815,Z2815⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4546 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,Z6080,Z1196,Z1196⟩,⟨(R u109 Z2314 109),(R Z7010 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3051⟩,⟨⟨Z300,(R (R Z5266 u32 32) u96 96),Z300,Z300⟩,⟨(R u93 Z1492 93),Z6382,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z7336,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨(R u12 Z569 12),(R (R Z5460 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1831,(R (R Z6572 u99 99) u104 104),Z1831,Z1831⟩,⟨(R Z2676 u124 124),(R Z7661 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3716⟩,⟨⟨Z968,(R (R (R Z5737 u32 32) u96 96) u106 106),Z968,Z968⟩,⟨(R (R Z2053 u8 8) u39 39),Z6754,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2835,(R Z7839 u64 64),Z2835,Z2835⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4655 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1239 72),Z6156,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u45 Z2331 45),(R Z7128 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u72 Z380 72),(R (R (R (R Z5341 u20 20) u26 26) u32 32) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1536 93),Z6432,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,(R Z7394 u64 64),Z2522,Z2522⟩,Z3462⟩,⟨⟨(R Z693 u16 16),(R Z5531 u27 27),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6594 u99 99),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2748,(R Z7745 u104 104),Z2748,Z2748⟩,Z3765⟩,⟨⟨Z1031,Z5805,Z1031,Z1031⟩,⟨Z2162,Z6819,Z2162,Z2162⟩,Z2867,(R Z4278 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5093,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1353,Z6214,Z1353,Z1353⟩,⟨(R u45 Z2385 45),Z7181,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5369 u20 20) u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7540 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R Z5606 u26 26) u32 32) u96 96),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1940,(R (R Z6626 u64 64) u104 104),Z1940,Z1940⟩,⟨Z2776,(R (R Z7781 u64 64) u99 99),Z2776,Z2776⟩,Z3861⟩,⟨⟨Z1095,(R Z5996 u99 99),Z1095,Z1095⟩,⟨(R Z2240 u99 99),(R Z6860 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u113 Z2927 113),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4519 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z6050,Z1154,Z1154⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6970 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3037⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5197 u20 20) u32 32) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1474 29),Z6284,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7270 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z554,(R Z5434 u26 26),Z554,Z554⟩,⟨Z1819,Z6546,Z1819,Z1819⟩,⟨(R Z2626 u99 99),(R Z7626 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3654⟩,⟨⟨Z927,(R (R Z5715 u32 32) u96 96),Z927,Z927⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6684,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2819 103),Z7820,(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4551 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z6088,Z1200,Z1200⟩,⟨(R u109 Z2318 109),Z7017,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨(R u72 Z329 72),Z5302,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1496 93),Z6402,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z7356,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5466 u106 106),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1835,(R Z6576 u99 99),Z1835,Z1835⟩,⟨(R Z2680 u124 124),Z7668,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3733⟩,⟨⟨Z979,(R (R Z5742 u32 32) u96 96),Z979,Z979⟩,⟨(R u45 Z2084 45),(R Z6763 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2844,(R Z7847 u64 64),Z2844,Z2844⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4703,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1249 u96 96),Z6186,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u45 Z2335 45),(R (R Z7137 u99 99) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3195⟩,⟨⟨(R u72 Z385 72),(R (R Z5350 u20 20) u26 26),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1569 29),Z6444,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),(R Z7503 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨(R u80 Z708 80),(R (R Z5536 u32 32) u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6599 u64 64) u99 99),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2757,Z7750,Z2757,Z2757⟩,Z3799⟩,⟨⟨Z1038,Z5962,Z1038,Z1038⟩,⟨Z2209,(R Z6839 u99 99),Z2209,Z2209⟩,Z2873,(R Z4300 u20 20)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5121 u26 26),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1357 u92 92),Z6228,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2398 45),Z7217,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3258⟩,⟨⟨Z466,(R (R Z5375 u20 20) u106 106),Z466,Z466⟩,⟨Z1734,Z6482,Z1734,Z1734⟩,⟨Z2575,(R Z7544 u104 104),Z2575,Z2575⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5632 u26 26) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1947,Z6644,Z1947,Z1947⟩,⟨Z2780,(R (R Z7790 u64 64) u99 99),Z2780,Z2780⟩,Z3874⟩,⟨⟨Z1114,Z6004,Z1114,Z1114⟩,⟨Z2244,(R Z6868 u64 64),Z2244,Z2244⟩,Z2942,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4463 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1133,Z6014,Z1133,Z1133⟩,⟨(R u12 Z2251 12),Z6894,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2990⟩,⟨⟨(R u65 Z232 65),(R (R Z5142 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,Z6256,Z1403,Z1403⟩,⟨(R u109 Z2420 109),(R Z7248 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3292⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5388 u20 20),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1754,(R Z6492 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2587 49),(R Z7560 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5658 u27 27) u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1957,Z6654,Z1957,Z1957⟩,⟨Z2785,(R Z7799 u104 104),Z2785,Z2785⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4532 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1172,Z6064,Z1172,Z1172⟩,⟨(R u45 Z2298 45),(R Z6993 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3044⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5247 u27 27) u32 32) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1485 93),Z6354,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2480 80),Z7285,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3328⟩,⟨⟨(R Z559 u76 76),(R Z5442 u26 26),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1824,Z6558,Z1824,Z1824⟩,⟨Z2661,(R Z7651 u64 64),Z2661,Z2661⟩,Z3691⟩,⟨⟨Z934,(R (R Z5721 u32 32) u96 96),Z934,Z934⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6708 u64 64),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2827 103),Z7827,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z6118,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2323 109),Z7061,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z5318 u20 20),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1509 29),(R Z6418 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R Z7370 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5479,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1858,(R Z6584 u99 99),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z7734 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩,⟨⟨Z1016,(R (R Z5749 u32 32) u96 96),Z1016,Z1016⟩,⟨Z2150,(R Z6771 u104 104),Z2150,Z2150⟩,Z2853,(R (R (R Z4270 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5066 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R Z6202 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2357 109),Z7153,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3206⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5357 u20 20) u27 27),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1594 93),(R Z6460 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z7524,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5587 u26 26) u27 27) u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1924,(R Z6608 u104 104),Z1924,Z1924⟩,⟨Z2769,(R Z7762 u64 64),Z2769,Z2769⟩,Z3818⟩,⟨⟨(R u29 Z1044 29),Z5982,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2222,(R (R Z6848 u99 99) u104 104),Z2222,Z2222⟩,Z2884,(R (R Z4327 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4476 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,Z6024,Z1142,Z1142⟩,⟨(R u60 Z2256 60),Z6910,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z255,(R (R Z5147 u32 32) u96 96),Z255,Z255⟩,⟨(R Z1409 u92 92),Z6267,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2424 109),Z7254,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3311 u124 124)⟩,⟨⟨Z512,(R Z5413 u20 20),Z512,Z512⟩,⟨(R Z1762 u106 106),(R Z6536 u99 99),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2591 49),(R (R Z7597 u99 99) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5694 u27 27),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1972 u104 104),Z6664,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2805,(R Z7803 u104 104),Z2805,Z2805⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4538 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,(R Z6072 u104 104),Z1187,Z1187⟩,⟨(R u45 Z2306 45),(R Z7004 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3048 u124 124)⟩,⟨⟨Z291,(R (R Z5262 u32 32) u96 96),Z291,Z291⟩,⟨(R u93 Z1489 93),Z6376,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z7322,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3337⟩,⟨⟨(R Z563 u76 76),(R (R (R Z5457 u32 32) u96 96) u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1828,(R Z6568 u64 64),Z1828,Z1828⟩,⟨Z2670,(R Z7655 u99 99),Z2670,Z2670⟩,Z3710⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R (R Z5733 u32 32) u96 96) u106 106),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2047,Z6724,Z2047,Z2047⟩,⟨Z2831,(R Z7832 u64 64),Z2831,Z2831⟩,(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4596 u106 106),Z88,Z88⟩,⟨(R u72 Z1233 72),Z6148,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u109 Z2328 109),(R Z7110 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z344 103),(R (R (R Z5329 u20 20) u32 32) u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1533 93),Z6426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R Z7387 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5510 u26 26) u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6590 u99 99),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2734,(R Z7741 u104 104),Z2734,Z2734⟩,Z3761⟩,⟨⟨Z1022,(R Z5798 u106 106),Z1022,Z1022⟩,⟨Z2157,Z6808,Z2157,Z2157⟩,(R Z2862 u64 64),(R Z4274 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5089 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z6208,Z1343,Z1343⟩,⟨(R u109 Z2364 109),(R Z7166 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5366 u20 20) u32 32) u96 96) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6468,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7534 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩,⟨⟨Z776,(R (R (R Z5602 u26 26) u32 32) u96 96),Z776,Z776⟩,⟨Z1931,(R Z6616 u104 104),Z1931,Z1931⟩,⟨Z2773,(R (R Z7772 u99 99) u104 104),Z2773,Z2773⟩,Z3830⟩,⟨⟨(R u93 Z1082 93),(R Z5993 u99 99),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2237 u99 99),(R Z6856 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R Z2892 u104 104),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4515 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,Z6036,Z1146,Z1146⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6951 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u60 Z3000 60)⟩,⟨⟨(R Z269 u8 8),Z5163,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1468 29),Z6276,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7264 u64 64) u99 99),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u12 Z521 12),Z5422,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1789,Z6542,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩,⟨⟨Z924,(R (R Z5711 u32 32) u96 96),Z924,Z924⟩,⟨(R Z1976 u104 104),Z6676,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7811 u64 64) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4547 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,Z6082,Z1197,Z1197⟩,⟨(R u109 Z2315 109),(R Z7011 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z321 u8 8),(R (R Z5267 u32 32) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1493 93),Z6386,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7342 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5462 u32 32) u96 96),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1832,(R Z6573 u99 99),Z1832,Z1832⟩,⟨Z2677,(R Z7662 u104 104),Z2677,Z2677⟩,Z3718⟩,⟨⟨Z969,(R (R Z5738 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6755 u99 99),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,Z7844,Z2840,Z2840⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4667 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1240,(R Z6168 u64 64),Z1240,Z1240⟩,⟨(R u45 Z2332 45),(R Z7129 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5342 u20 20) u26 26),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1553,Z6434,Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R Z7396 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨(R Z694 u16 16),(R (R Z5532 u32 32) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1870 u104 104),(R Z6595 u99 99),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2749,(R (R Z7747 u64 64) u104 104),Z2749,Z2749⟩,Z3767⟩,⟨⟨Z1034,Z5954,Z1034,Z1034⟩,⟨Z2189,(R Z6821 u104 104),Z2189,Z2189⟩,Z2868,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5104 u32 32) u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1354 u92 92),Z6216,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2386 45),(R Z7187 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3237⟩,⟨⟨Z455,(R (R (R Z5371 u20 20) u32 32) u96 96),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7541 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z5607 u26 26) u32 32) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1943,(R (R Z6628 u64 64) u104 104),Z1943,Z1943⟩,⟨Z2777,(R Z7782 u99 99),Z2777,Z2777⟩,Z3866⟩,⟨⟨Z1107,(R Z5998 u104 104),Z1107,Z1107⟩,⟨(R Z2241 u99 99),(R (R Z6862 u64 64) u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u113 Z2928 113),(R (R Z4377 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4520 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,Z6052,Z1155,Z1155⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6973 u99 99),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3038⟩,⟨⟨(R u72 Z277 72),(R (R Z5211 u32 32) u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1476 29),Z6288,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2468 80),(R (R Z7271 u64 64) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3319⟩,⟨⟨Z555,(R (R Z5436 u26 26) u106 106),Z555,Z555⟩,⟨Z1820,Z6548,Z1820,Z1820⟩,⟨Z2628,(R Z7643 u99 99),Z2628,Z2628⟩,Z3656⟩,⟨⟨Z928,(R (R Z5716 u32 32) u96 96),Z928,Z928⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6688 u64 64),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2820,Z7821,Z2820,Z2820⟩,(R (R Z4147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4552 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,Z6092,Z1201,Z1201⟩,⟨(R u109 Z2319 109),(R Z7021 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5313 u20 20),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1497 93),Z6410,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z7361 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨(R u12 Z580 12),Z5469,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1836,(R Z6578 u99 99),Z1836,Z1836⟩,⟨Z2681,Z7670,Z2681,Z2681⟩,Z3735⟩,⟨⟨Z980,(R (R Z5743 u32 32) u96 96),Z980,Z980⟩,⟨(R u109 Z2121 109),Z6766,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R Z7848 u64 64),Z2846,Z2846⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4731,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,Z6194,Z1254,Z1254⟩,⟨(R u45 Z2336 45),(R Z7138 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3196⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R (R (R Z5352 u20 20) u27 27) u32 32) u96 96),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1590 93),(R Z6448 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z7504 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩,⟨⟨(R u80 Z710 80),(R (R Z5537 u32 32) u96 96),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u109 Z1905 109),(R (R Z6600 u64 64) u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,(R Z7753 u64 64),Z2762,Z2762⟩,Z3800⟩,⟨⟨(R Z1039 u92 92),Z5964,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2210,(R Z6840 u104 104),Z2210,Z2210⟩,Z2875,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z5127 u27 27) u32 32) u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,Z6242,Z1358,Z1358⟩,⟨(R u109 Z2409 109),(R Z7219 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3259⟩,⟨⟨(R u12 Z472 12),(R Z5380 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1735,Z6484,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5653 u27 27) u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1948,Z6648,Z1948,Z1948⟩,⟨Z2781,(R (R Z7793 u64 64) u99 99),Z2781,Z2781⟩,Z3875⟩,⟨⟨Z1119,Z6006,Z1119,Z1119⟩,⟨(R u60 Z2245 60),(R Z6873 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z2946,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4470 u27 27) u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z6016,Z1134,Z1134⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6900 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z5143 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,(R Z6258 u99 99),Z1406,Z1406⟩,⟨(R u109 Z2421 109),(R Z7249 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3293⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5389 u20 20),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1759 u106 106),(R Z6533 u99 99),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2588 49),(R Z7589 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨Z883,(R (R (R Z5659 u27 27) u32 32) u96 96),Z883,Z883⟩,⟨Z1967,Z6656,Z1967,Z1967⟩,⟨Z2786,(R Z7800 u104 104),Z2786,Z2786⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4534 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R Z6066 u99 99),Z1181,Z1181⟩,⟨(R u45 Z2299 45),Z6994,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3045⟩,⟨⟨(R u72 Z287 72),(R (R Z5258 u32 32) u96 96),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1486 93),Z6362,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),(R Z7286 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3331⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5443 u27 27) u32 32) u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1825,Z6560,Z1825,Z1825⟩,⟨Z2664,(R (R Z7652 u99 99) u104 104),Z2664,Z2664⟩,Z3696⟩,⟨⟨Z936,(R (R Z5723 u32 32) u96 96),Z936,Z936⟩,⟨Z2041,(R Z6712 u64 64),Z2041,Z2041⟩,⟨Z2828,(R Z7829 u64 64),Z2828,Z2828⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1228,(R Z6134 u99 99),Z1228,Z1228⟩,⟨(R u109 Z2324 109),(R Z7067 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5320 u20 20) u106 106),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1510 29),(R Z6420 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),(R Z7371 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5480,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1859,(R Z6586 u99 99),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7735 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩,⟨⟨Z1018,(R (R Z5752 u32 32) u96 96),Z1018,Z1018⟩,⟨Z2151,Z6772,Z2151,Z2151⟩,Z2856,(R (R (R Z4271 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5075 u20 20) u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R Z6204 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2358 109),(R Z7157 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3207⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z5359 u20 20) u27 27),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1595 93),(R Z6462 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z7530 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5598 u26 26) u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1925,(R Z6610 u104 104),Z1925,Z1925⟩,⟨Z2770,(R (R Z7769 u99 99) u104 104),Z2770,Z2770⟩,Z3825⟩,⟨⟨(R u93 Z1070 93),Z5984,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2225,(R Z6849 u99 99),Z2225,Z2225⟩,(R Z2889 u104 104),(R (R Z4328 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4492 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,(R Z6026 u64 64),Z1143,Z1143⟩,⟨(R u12 Z2257 12),Z6925,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z2997 u106 106)⟩,⟨⟨Z256,Z5148,Z256,Z256⟩,⟨(R Z1410 u92 92),Z6268,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2435,(R (R Z7257 u99 99) u104 104),Z2435,Z2435⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u12 Z513 12),(R Z5414 u20 20),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1763 u106 106),(R Z6538 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),(R Z7598 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨Z920,(R Z5697 u27 27),Z920,Z920⟩,⟨(R Z1973 u104 104),Z6668,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2809,(R (R Z7807 u64 64) u104 104),Z2809,Z2809⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4539 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z6074,Z1193,Z1193⟩,⟨(R u45 Z2312 45),(R (R Z7008 u64 64) u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z293,(R (R Z5263 u32 32) u96 96),Z293,Z293⟩,⟨(R u93 Z1490 93),Z6378,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),(R Z7323 u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3341⟩,⟨⟨(R u12 Z567 12),(R (R Z5458 u32 32) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1829,(R (R Z6570 u99 99) u104 104),Z1829,Z1829⟩,⟨Z2673,(R (R Z7659 u64 64) u99 99),Z2673,Z2673⟩,Z3712⟩,⟨⟨(R Z962 u27 27),(R (R (R Z5734 u32 32) u96 96) u106 106),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z2051 u39 39),Z6748,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),Z7835,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4600,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1234,Z6150,Z1234,Z1234⟩,⟨Z2329,Z7111,Z2329,Z2329⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 Z345 103),(R Z5330 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1534 93),Z6428,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z7390,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5521 u27 27) u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6591 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2736,(R Z7742 u104 104),Z2736,Z2736⟩,Z3762⟩,⟨⟨Z1025,(R Z5800 u106 106),Z1025,Z1025⟩,⟨Z2158,(R Z6809 u99 99),Z2158,Z2158⟩,(R Z2864 u64 64),(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5091 u32 32) u96 96),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1350,Z6210,Z1350,Z1350⟩,⟨(R u109 Z2365 109),Z7176,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5367 u20 20) u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6470,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7538 u64 64) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R Z5603 u26 26) u32 32) u96 96),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1936,(R Z6620 u104 104),Z1936,Z1936⟩,⟨Z2774,(R (R (R Z7775 u64 64) u99 99) u104 104),Z2774,Z2774⟩,Z3854⟩,⟨⟨(R u93 Z1083 93),(R Z5994 u99 99),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2238,(R Z6857 u104 104),Z2238,Z2238⟩,Z2893,(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4516 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z6038,Z1147,Z1147⟩,⟨Z2273,Z6952,Z2273,Z2273⟩,(R u60 Z3005 60)⟩,⟨⟨(R Z270 u8 8),Z5164,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1472 29),Z6278,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7265 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z550,(R (R (R Z5432 u26 26) u32 32) u96 96),Z550,Z550⟩,⟨(R Z1791 u39 39),Z6543,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7617 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩,⟨⟨Z925,(R (R Z5712 u32 32) u96 96),Z925,Z925⟩,⟨(R u103 Z2019 103),Z6680,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2817,(R (R Z7814 u64 64) u104 104),Z2817,Z2817⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4548 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,Z6084,Z1198,Z1198⟩,⟨(R u109 Z2316 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5278 u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),(R Z6398 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z7353 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R u12 Z574 12),(R (R Z5463 u32 32) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1833,(R Z6574 u99 99),Z1833,Z1833⟩,⟨(R Z2678 u124 124),(R (R Z7666 u64 64) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3719⟩,⟨⟨Z970,(R (R Z5739 u32 32) u96 96),Z970,Z970⟩,⟨(R Z2056 u8 8),(R Z6756 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2841,(R Z7845 u64 64),Z2841,Z2841⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4668 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z1243 72),Z6172,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u45 Z2333 45),Z7130,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u72 Z382 72),(R (R Z5343 u20 20) u26 26),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1567 29),Z6436,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),(R Z7397 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨(R Z695 u16 16),(R (R Z5533 u32 32) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1871,(R Z6596 u99 99),Z1871,Z1871⟩,⟨Z2750,Z7748,Z2750,Z2750⟩,Z3793⟩,⟨⟨(R Z1036 u92 92),Z5956,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2197,Z6822,Z2197,Z2197⟩,Z2870,(R (R Z4286 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R Z5116 u26 26) u32 32) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1355 u92 92),Z6218,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2394 45),(R Z7207 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3242⟩,⟨⟨Z459,(R (R (R Z5372 u20 20) u32 32) u96 96),Z459,Z459⟩,⟨Z1712,Z6478,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z7542 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5608 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1945,Z6632,Z1945,Z1945⟩,⟨Z2778,(R (R Z7786 u64 64) u99 99),Z2778,Z2778⟩,Z3868⟩,⟨⟨Z1108,(R Z6000 u104 104),Z1108,Z1108⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,(R u113 Z2933 113),(R (R Z4378 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4527 u32 32) u96 96) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z6054,Z1158,Z1158⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6974 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3041⟩,⟨⟨Z282,Z5213,Z282,Z282⟩,⟨(R u29 Z1477 29),(R Z6290 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2471 80),Z7272,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3320⟩,⟨⟨Z556,(R Z5438 u26 26),Z556,Z556⟩,⟨Z1821,Z6550,Z1821,Z1821⟩,⟨(R u60 Z2645 60),(R Z7644 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3675⟩,⟨⟨Z931,(R (R (R Z5718 u32 32) u96 96) u106 106),Z931,Z931⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6692,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z7822 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4553,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1205,Z6094,Z1205,Z1205⟩,⟨(R u109 Z2320 109),(R Z7026 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R u72 Z332 72),(R (R Z5314 u20 20) u26 26),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1499 93),Z6412,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R Z7362 u99 99) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3378⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5474 u106 106),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1837,(R Z6579 u99 99),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7672 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3737⟩,⟨⟨Z985,(R (R Z5745 u32 32) u96 96),Z985,Z985⟩,⟨(R u109 Z2122 109),Z6767,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2847,Z4252⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4732,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z6196,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2337 45),(R (R Z7144 u64 64) u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3199⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5353 u20 20) u27 27),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1591 93),Z6454,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z7505,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩,⟨⟨Z722,(R (R Z5538 u32 32) u96 96),Z722,Z722⟩,⟨(R u109 Z1906 109),(R Z6602 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z7754,Z2763,Z2763⟩,Z3811⟩,⟨⟨(R Z1040 u92 92),Z5974,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2211,Z6841,Z2211,Z2211⟩,Z2877,(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5138 u32 32) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1359 u92 92),Z6244,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7230 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3260⟩,⟨⟨Z491,(R (R Z5383 u20 20) u106 106),Z491,Z491⟩,⟨Z1736,Z6486,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z7547,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5654 u27 27) u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1949,(R Z6649 u64 64),Z1949,Z1949⟩,⟨Z2782,(R (R Z7796 u64 64) u99 99),Z2782,Z2782⟩,Z3876⟩,⟨⟨Z1125,Z6008,Z1125,Z1125⟩,⟨(R u12 Z2246 12),Z6876,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2952,(R (R Z4422 u26 26) u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27546 ok27546)
