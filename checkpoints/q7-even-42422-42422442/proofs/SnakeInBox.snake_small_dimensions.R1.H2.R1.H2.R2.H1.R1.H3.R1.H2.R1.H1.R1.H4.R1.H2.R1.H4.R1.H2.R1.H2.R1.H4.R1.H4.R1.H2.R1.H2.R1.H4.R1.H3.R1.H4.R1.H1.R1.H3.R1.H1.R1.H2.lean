import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s38427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424537) (lf 8559964871516177481748) (lf 90117)) (node (lf 127005338427527) (lf 900825483422752832) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 1130511270421233712) (lf 14832804045) (lf 14832804045))) (node (node (lf 4899086345) (lf 3457357) (lf 6789149506826970382372) (lf 4899086345)) (node (lf 8707709976289488486540) (lf 16912769148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503909063) (lf 7896161336625625464904) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750796) (lf 89620801110032) (lf 7674737344151785357360) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 7822203199355556839452) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 698139315498287116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683465875464) (lf 963857187447791646) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 1071941933398343700) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896633) (lf 8707538819708075819020) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597579) (lf 3309861) (lf 7305703368091958116372) (lf 1597579)) (node (lf 3825606693) (lf 1144019866924638272) (lf 3825606693) (lf 3825606693)) (node (lf 17114325167) (lf 8265105214304626065460) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 1130511270958104632) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740957888523) (lf 3473755) (lf 7305739405685070168100) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 783720896249823248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028805) (lf 138552156323916) (lf 7047028805) (lf 7047028805)) (node (lf 7449927751) (lf 6051162634893771505672) (lf 7449927751) (lf 7449927751))) (node (node (lf 3557007381) (lf 117653516083216) (lf 9002947957855609290808) (lf 3557007381)) (node (lf 103916265447589) (lf 105563585773596) (lf 103916265447589) (lf 103916265447589)) (node (lf 13624729743) (lf 1130517865075179532) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 7305739390291907379208) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861581) (lf 954857689941966892) (lf 12684861581) (lf 12684861581)) (node (lf 499763) (lf 100067101294636) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 1130531059885998102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566573) (lf 7305703363693911605260) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 6493992586751244533782) (lf 10000375941)) (node (lf 11745452171) (lf 13691543628) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 8265060179407863906358) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 936856485035114564) (lf 876645) (lf 876645))) (node (node (lf 918820095354028164) (lf 3342701) (lf 8560226089090658467876) (lf 918820095354028164)) (node (lf 8781442908838841073806) (lf 900825483422728208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 1130480481410842632) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 5534689829625983565832) (lf 1908841) (lf 1908841))) (node (node (lf 954862087519248516) (lf 783712101566103580) (lf 9076734941847163109446) (lf 954862087519248516)) (node (lf 31339772698647) (lf 138548935098396) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513254010118275088) (lf 882790748645785614) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16980549845) (lf 8707754990291166740488) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100797085) (lf 11678277678) (lf 15100797085) (lf 15100797085)) (node (lf 1466539) (lf 138550008840236) (lf 1466539) (lf 1466539)) (node (lf 614427) (lf 1044925283906158628) (lf 614427) (lf 614427)) (node (lf 1148555359906676926) (lf 6493920524759159963662) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 7305703369191469744150) (lf 4764917767)) (node (lf 97318390292621) (lf 1008923977362178134) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1062958374113345606) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3309943) (lf 9002839861568947552294) (lf 10671480967)) (node (lf 106114751783085) (lf 1144030862041055248) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 7231799291609604079624) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 819742003734659206) (lf 1144003926019784732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505339063) (lf 9371765731446508404766) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852433477) (lf 747682760227078164) (lf 7852433477) (lf 7852433477)) (node (lf 17114783987) (lf 7305550241306580729868) (lf 17114783987) (lf 17114783987))) (node (node (lf 3557138469) (lf 864791194952532022) (lf 3557138469) (lf 3557138469)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1130517866820010022) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 9076536752677232869390) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 6789140490831622602772) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 954868679756505152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341879) (lf 7527172400960118521908) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1130517867491098672) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3211601) (lf 8560036937906308562980) (lf 109960357789828)) (node (lf 26941189349415) (lf 17046683715) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120453701) (lf 117661166649416) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1130538761970434152) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 95668450738192) (lf 9002902917461288992816) (lf 1543675923)) (node (lf 64324987297813) (lf 9371729701549977747484) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 738675560435449868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 9002758780282980319240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302683) (lf 10603749406) (lf 1302683) (lf 1302683)) (node (lf 4362543159) (lf 7084333445201925619756) (lf 4362543159) (lf 4362543159)) (node (lf 7986667543) (lf 738675561106538518) (lf 7986667543) (lf 7986667543)) (node (lf 135256306679992) (lf 7231862344203410636812) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8781478922788425629716) (lf 1089541)) (node (lf 7046897701) (lf 954873077803057219) (lf 7046897701) (lf 7046897701)) (node (lf 11806208975238779568176) (lf 9371954894725486215220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 1130517868027969592) (lf 2089183) (lf 2089183))) (node (node (lf 42334217707533) (lf 3162467) (lf 8781478931584518651940) (lf 42334217707533)) (node (lf 131403519221931) (lf 963864884028997648) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436416009) (lf 123159530176596) (lf 5436416009) (lf 5436416009)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 1335312) (lf 8560181070686570725444) (lf 99516339626131)) (node (lf 134702591025301) (lf 7822338307344378200092) (lf 134702591025301) (lf 134702591025301)) (node (lf 999913480043151502) (lf 1130533258238197772) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007157) (lf 8781478916191355863048) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 11543273516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 7527172396562072010796) (lf 516139) (lf 516139)) (node (lf 6510272585) (lf 1107970730551590934) (lf 6510272585) (lf 6510272585)) (node (lf 139104664527037) (lf 9002803818478277361676) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 7674584207470803320854) (lf 13221666949)) (node (lf 26941055131685) (lf 1135019264605519939) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 9371909859828724056118) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 1062957274601717828) (lf 843811) (lf 843811))) (node (node (lf 918828892453707908) (lf 3285391) (lf 9076734923155465437220) (lf 918828892453707908)) (node (lf 1450033) (lf 954873077803057168) (lf 1450033) (lf 1450033)) (node (lf 1044945627757707400) (lf 1130484879457419272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 6789068426640514777096) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3691241495) (lf 864780749122306076) (lf 9076870049835984470086) (lf 3691241495)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 936833944174329870) (lf 15101206733) (lf 15101206733)) (node (lf 16443416757) (lf 8707800026287440527368) (lf 16443416757) (lf 16443416757))) (node (node (lf 15033680028) (lf 819754099167117364) (lf 15033680028) (lf 15033680028)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1130537657895387172) (lf 1810635) (lf 1810635)) (node (lf 8523620417) (lf 6493929531958414721038) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 9076590800270807924758) (lf 11208302727)) (node (lf 103915728511141) (lf 1135024764781297750) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 9298113881832055013440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3391869) (lf 8560118009296671146032) (lf 9346855575561)) (node (lf 12886352046) (lf 15033171984) (lf 12886352046) (lf 12886352046)) (node (lf 100344827885064449117683724) (lf 1130517864806744072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 8707538817509052563464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419851398) (lf 783713201077731358) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 828747553519894548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 6493920523659648335884) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692565637) (lf 954863187500105782) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559197) (lf 112161863598126) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 1130533259983028262) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 7305703364793423233038) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8560027921910960783380) (lf 1335429)) (node (lf 2617548809) (lf 1008911880586788928) (lf 2617548809) (lf 2617548809)) (node (lf 12953575607) (lf 9298059832039456702516) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 1130533260654116912) (lf 8523620447) (lf 8523620447))) (node (node (lf 13422895236) (lf 3424599) (lf 7305703376888051138596) (lf 13422895236)) (node (lf 61026184060943) (lf 810733698323546128) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 9372081006510169096264) (lf 5436416071) (lf 5436416071)) (node (lf 15369543845) (lf 1130537662727225452) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 105557613084688) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 8264952078723155656732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027415751) (lf 1130500272888872972) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 7305703361494888349704) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478020865789331144716) (lf 1144001175226966046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 95669054717996) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 828747553654112278) (lf 118211661586583) (lf 118211661586583)) (node (lf 16376463544) (lf 8781388846397831544844) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 7046832137) (lf 13423370312) (lf 7046832137) (lf 7046832137)) (node (lf 12953559217) (lf 7379562420672666271798) (lf 12953559217) (lf 12953559217)) (node (lf 794719) (lf 1130533261190987832) (lf 794719) (lf 794719))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 7674728330355460833316) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 963865983540641808) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147973) (lf 123159664394326) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 5460875831733246869512) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670533) (lf 138546787147792) (lf 8560226106682844512324) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 7896161312436369653788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978770662473870) (lf 698140415144149006) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13724936101522781667380) (lf 7674728314962298044424) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10551960982613777399822) (lf 810743601377476654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 7896125292435443646508) (lf 1548467) (lf 1548467)) (node (lf 794709) (lf 1130500274499485732) (lf 794709) (lf 794709)) (node (lf 1139548160517701820) (lf 9002839847275296391180) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 9002749780780306956310) (lf 1006706695)) (node (lf 59926672416781) (lf 963886881576763476) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 138550679928886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1098986071620747332) (lf 1925349) (lf 1925349))) (node (node (lf 9961376916589078724614) (lf 3228021) (lf 7231916401692590342182) (lf 9961376916589078724614)) (node (lf 4362477615) (lf 1135017065582231568) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 1130493675550572552) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 8707529810309797806088) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546408279781031942) (lf 954852741669879836) (lf 9076861048134287851600) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 8264952079822667284510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 1062934733740933134) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 9076842994153359736840) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15033958556) (lf 954862087988478004) (lf 15033958556) (lf 15033958556)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 828753594659684379) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 6493992582353198022670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 9076626829067826954262) (lf 13355835527)) (node (lf 130304812916909) (lf 1144031966183538774) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504451858498) (lf 123158187999296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258181) (lf 1130533262801600592) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3359103) (lf 9076626843361478115376) (lf 44531361898505)) (node (lf 12282405043) (lf 8264852999531353325596) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 1130533257969762312) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 6493992579054663139336) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 188437) (lf 864780749256523806) (lf 188437) (lf 188437)) (node (lf 135802505322663) (lf 7822338308443889827870) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 891797948303196180) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871))) (node (node (lf 1026915284114751620) (lf 1008906383028650038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980091061) (lf 8265105211006091182126) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1130537658029604902) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 7674737325460087685134) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 6494001592850987663380) (lf 1335431)) (node (lf 7046832167) (lf 13087801408) (lf 7046832167) (lf 7046832167)) (node (lf 12819292335) (lf 7896161325630509187124) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1130537658700693552) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476770955) (lf 3277145) (lf 8781442902787499622436) (lf 11476770955)) (node (lf 61026049777679) (lf 900806791724777488) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899528713) (lf 9371900864724097204300) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 1130538762373087342) (lf 7986815079) (lf 7986815079))) (node (node (lf 1220629) (lf 112155286593552) (lf 8707755016679445807160) (lf 1220629)) (node (lf 134702591025331) (lf 100066027552796) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730823) (lf 1130511268005314572) (lf 16040730823) (lf 16040730823)) (node (lf 7986913395) (lf 8781442887394336833544) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127663780156267462668) (lf 819749701120606252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 891797948437413910) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 6789149493632830849036) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9076734914359372414996) (lf 9463472261)) (node (lf 3154485291) (lf 954875276826345539) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 1107986673805738040) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293049477) (lf 3178861) (lf 9076680879959936892964) (lf 95118293049477)) (node (lf 131404458746023) (lf 900818886352863248) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147913) (lf 138553498501216) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 7231763262812585050120) (lf 16577781959) (lf 16577781959))) (node (node (lf 954848892909928580) (lf 711654507528044572) (lf 9076843027138708570180) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 1130494775464869902) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 9002893888271801679880) (lf 16443662549) (lf 16443662549))) (node (node (lf 12819095695) (lf 954858789453594670) (lf 12819095695) (lf 12819095695)) (node (lf 1564851) (lf 117659287601196) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 8707908114877520871436) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 7305658333195195957270) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 1135023665269669972) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713432342661) (lf 7896107289032050409536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 936857584546742342) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3211639) (lf 9076590809066900946982) (lf 96217938911371)) (node (lf 3288702993) (lf 13690830864) (lf 3288702993) (lf 3288702993)) (node (lf 15772246155) (lf 1130500272620437512) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 6051207670890045292552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488007) (lf 10940022812) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 7896026205547059920926) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 698140415546802196) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386258998) (lf 5534662810227242549260) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 7674584203072756809742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 9003056025554968707094) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 1135030262339436640) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736550504384708614) (lf 7822338331533634011208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 1107999867945271376) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3211649) (lf 8707746005082144538672) (lf 44533509398541)) (node (lf 16308953267) (lf 7527046286976412385308) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 1130537656016338952) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8707601867903835865096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825377289) (lf 918821190502998046) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925142) (lf 116558836432926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 1044920335634071572) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 6493929530858903093260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691372583) (lf 1135007172595253302) (lf 3691372583) (lf 3691372583)) (node (lf 9298023808193998979228) (lf 138550143057966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305045) (lf 828759098861748272) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 6493929535256949604372) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 9002686729286012026900) (lf 286725)) (node (lf 819750800901554310) (lf 918839888039215168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523358271) (lf 7379562419573154644020) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 891809493645049904) (lf 16980353237) (lf 16980353237))) (node (node (lf 4899086345) (lf 3490125) (lf 7231871364596804927524) (lf 4899086345)) (node (lf 8707709974640019669132) (lf 16912449603) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 116561655005256) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750792) (lf 86865915133968) (lf 8560181059691454447664) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 666609718919331852) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 7674593206973476683784) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 237595) (lf 1008895937332641822) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 6125057699778824273932) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335443) (lf 3326245) (lf 7674638249566820237332) (lf 1335443)) (node (lf 3288637449) (lf 918844286085726280) (lf 3288637449) (lf 3288637449)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 891813891691561016) (lf 1827031) (lf 1827031))) (node (node (lf 15944059559941) (lf 3539291) (lf 7674674287159932289060) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 900814488306286608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899512329) (lf 139651667968076) (lf 4899512329) (lf 4899512329)) (node (lf 7449927719) (lf 6493884492663606050824) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704491029) (lf 117660831105040) (lf 9003074058645175894072) (lf 5704491029)) (node (lf 103916265447573) (lf 7527172387765978988572) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966907023) (lf 1044920335097200652) (lf 14966907023) (lf 14966907023)) (node (lf 16577880243) (lf 7674674271766769500168) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 963877534184423468) (lf 14832345229) (lf 14832345229)) (node (lf 499755) (lf 7527136367765052981292) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1062934734277804054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389501021) (lf 7674638245168773726220) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 6789140491931134230550) (lf 11074117765)) (node (lf 15772016811) (lf 13690830915) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1130517868833275972) (lf 942181) (lf 942181))) (node (node (lf 918828891447050372) (lf 3162479) (lf 8707800041680603316260) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 1008911876090232848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249747652) (lf 698136016694919176) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 6051198663690790535176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1237015) (lf 810737553593761820) (lf 8707908146763358076998) (lf 1237015)) (node (lf 65424767508519) (lf 139648446742556) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513262256791027728) (lf 1130511268139532302) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16980549813) (lf 8781541966586139164680) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075615) (lf 11677491246) (lf 15101075615) (lf 15101075615)) (node (lf 1466523) (lf 139649520484396) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 1130531060825522212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 6789068429939049660430) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7674638250666331865110) (lf 4765048839)) (node (lf 130304007577771) (lf 14362632278) (lf 130304007577771) (lf 130304007577771)) (node (lf 125908377182341) (lf 7896161332227578953792) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 1130533262130511942) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3449251) (lf 8707908129171172032550) (lf 11745222791)) (node (lf 105564995961004) (lf 1008923970718318608) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162573) (lf 891797947497889800) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590572) (lf 7305586267904576503816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 963857191810515078) (lf 1144000075715338268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107859607) (lf 7379562407478526738462) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 1130494775867523092) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 7674485122781442850828) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414894044026257412) (lf 900819991971561526) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 7822338317239982850094) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1044926383417786406) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 6494001589552452780046) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 7231862348601457147924) (lf 1106053)) (node (lf 8486322024707295297670) (lf 954870336271843392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 7822320306140008218676) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1044931880975925296) (lf 16980353181) (lf 16980353181))) (node (node (lf 109960357789828) (lf 3244369) (lf 8707610890496253411364) (lf 109960357789828)) (node (lf 26941189349391) (lf 17047249022) (lf 26941189349391) (lf 26941189349391)) (node (lf 4899528773) (lf 123158724870216) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 1071986464089030764) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 98966985670672) (lf 9076689893756261417008) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7084360458003596869660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 747682759690207244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 9076545756577952743432) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 1134996726899245086) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 7379481350381815316524) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 747682760361295894) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779576) (lf 7305649320498383061004) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 872488965) (lf 3309863) (lf 9076626827968315326484) (lf 872488965)) (node (lf 7046733833) (lf 963880277192015939) (lf 7046733833) (lf 7046733833)) (node (lf 12953575609) (lf 138550545711156) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 1044936279022436408) (lf 1826975) (lf 1826975))) (node (node (lf 42334217805837) (lf 3195235) (lf 9002839860469435924516) (lf 42334217805837)) (node (lf 105015240155303) (lf 11543085072) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874249) (lf 9298167936022699835476) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 7674476113383164837896) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 548880) (lf 8707755023276515573828) (lf 117108525670547)) (node (lf 103915996881045) (lf 8265060165114212745244) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074081079438) (lf 1071941932861472780) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727329169461) (lf 9002839845076273135624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 7822320301741961707564) (lf 417835) (lf 417835)) (node (lf 794711) (lf 747687708499165220) (lf 794711) (lf 794711)) (node (lf 1139548161054703836) (lf 7231952416195958210572) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 8560027923010472411158) (lf 13221798021)) (node (lf 24741897609229) (lf 1144026466477916236) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943860034904130) (lf 123157516910646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942147) (lf 1130533261996294212) (lf 942147) (lf 942147))) (node (node (lf 1171471) (lf 3482023) (lf 8707908128071660404772) (lf 1171471)) (node (lf 3288719405) (lf 963880277192015888) (lf 3288719405) (lf 3288719405)) (node (lf 1044949476249747592) (lf 698140414741495816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 5838725143) (lf 900805692213452828) (lf 9076897071433748742214) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 8264925058224903012382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206729) (lf 1130517865209397262) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 9002947931467330224136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188507292) (lf 864790095440904244) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056347) (lf 7084369475098456277038) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 8389402689) (lf 6789077437138304417806) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 7305739397988488773654) (lf 13355786375)) (node (lf 97318390243469) (lf 1135024762163740739) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 8265105220901695832128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1044949473161969744) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 3416479) (lf 8707691961886615994416) (lf 26939175854093)) (node (lf 12886352044) (lf 16912449552) (lf 12886352044) (lf 12886352044)) (node (lf 100344827939109294114947084) (lf 1044920334828765192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 9002686722688942260232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 7822320294045380313118) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 828743703551475732) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 6789068428839538032652) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229436549) (lf 954863182198366262) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980123837) (lf 8265096203806836424750) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 1071947981182058534) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 7674638246268285353998) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8707601874500905631764) (lf 1597573)) (node (lf 7046750245) (lf 1008913531800387648) (lf 7046750245) (lf 7046750245)) (node (lf 12953575599) (lf 9371846808334429126708) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 1071953478740197424) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 3539287) (lf 7674638258362913259556) (lf 1138699)) (node (lf 25841409253391) (lf 900805692213133328) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874311) (lf 8265096220299510841420) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1108015261108060268) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14161207443) (lf 109955994902544) (lf 8707746009480191049784) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730827) (lf 828747552983023628) (lf 16040730827) (lf 16040730827)) (node (lf 17114718383) (lf 7674638242969750470664) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478164980977407000588) (lf 783720904101576748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 466997) (lf 7379508371979579588652) (lf 466997) (lf 466997)) (node (lf 135804116164759) (lf 1130504671606538262) (lf 135804116164759) (lf 135804116164759)) (node (lf 1024123) (lf 9002749775282748817420) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 8560181044298291658772) (lf 4630618117)) (node (lf 7046897673) (lf 1135017065582231619) (lf 7046897673) (lf 7046897673)) (node (lf 12953526449) (lf 7527136373262611120182) (lf 12953526449) (lf 12953526449)) (node (lf 794717) (lf 1071957876786708536) (lf 794717) (lf 794717))) (node (node (lf 81000834017453136196747268) (lf 3211625) (lf 8560172045895129923620) (lf 81000834017453136196747268)) (node (lf 131403519221903) (lf 1008901980485435408) (lf 131403519221903) (lf 131403519221903)) (node (lf 110514274869385) (lf 9298167937122211463254) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 5534662808028219293704) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136348821) (lf 139648916504592) (lf 8707800059272789360708) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 8265096193911231774748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 8560172030501967134728) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671546511) (lf 819750800632234030) (lf 10671546511) (lf 10671546511)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 696393) (lf 828752501791981604) (lf 696393) (lf 696393)) (node (lf 9335178535360133824700) (lf 7305793435686459179020) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 9076536757075279380502) (lf 1543577607)) (node (lf 59926403915789) (lf 14228414548) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 139650191573046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 7674638259462424887334) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 1144024264971190288) (lf 3288719377) (lf 3288719377)) (node (lf 13758980235) (lf 747682759421771784) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 8781316786604770230280) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 9076861061328427384936) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8781713103371979554824) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 954870335466537012) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 100067235512366) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 828753601303609382) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 6789140487533087719438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 8707745990788493377558) (lf 11208417415)) (node (lf 130304007577741) (lf 15033720928) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027664485213765386246) (lf 9298167925027583557696) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 1071971070926241872) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398543) (lf 3383707) (lf 7305793455477668479024) (lf 44533509398543)) (node (lf 12148170899) (lf 86871887822876) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 1071941932593037320) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 6789140484234552836104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825393673) (lf 864777994370547742) (lf 3825393673) (lf 3825393673)) (node (lf 135801968320663) (lf 7896125284738862252062) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1130512368053829652) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 8559955859918876213260) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682161262724) (lf 1008913531129298998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12684992669) (lf 117659421818926) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1107976778201088038) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 9076861011850404134926) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 6789149498030877360148) (lf 1597575)) (node (lf 3825524745) (lf 1135012670153392192) (lf 3825524745) (lf 3825524745)) (node (lf 12819292319) (lf 8265096207105371308084) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1107982275759226928) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3359067) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 918821190502694928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259986953) (lf 117661435084876) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 5239505895649074839560) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946329107) (lf 112163272884240) (lf 9002902921859335503928) (lf 1946329107)) (node (lf 99517816152213) (lf 7379562406379015110684) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027382927) (lf 891797947766325260) (lf 14027382927) (lf 14027382927)) (node (lf 16577896691) (lf 9002803816279254106120) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312397) (lf 918828887084204067) (lf 10537312397) (lf 10537312397)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 936833944711200790) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 8707610877302113878028) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 9076843000750429503508) (lf 10000343173)) (node (lf 11745468587) (lf 963882476215304259) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 7896107283534492270646) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 1130538758749208632) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479093893) (lf 3244397) (lf 7674737337554715590692) (lf 112710479093893)) (node (lf 131403384938639) (lf 954862082686615568) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 139653010145376) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7305550239107557474312) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087519248530) (lf 774708756574732316) (lf 9076861041537218084932) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 792718756098211854) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662517) (lf 9076680864566774104072) (lf 16443662517) (lf 16443662517))) (node (node (lf 14966841503) (lf 963865983540813870) (lf 14966841503) (lf 14966841503)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130512369127571492) (lf 761931) (lf 761931)) (node (lf 1148555360443678942) (lf 9076861010750892507148) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 9076545764274534137878) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 1135023667417153620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377215173) (lf 109964048269376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1130517868967493702) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3228023) (lf 7231952430489609371686) (lf 10671480971)) (node (lf 35737416605713) (lf 1135019264605519888) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 828747552714588168) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 10469531676) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 6051171644292049518604) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 105564793733166) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 891803996086911014) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 8560027918612425900046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3342663) (lf 9076861016248450646038) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1135030264486920288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430052551) (lf 112163608428616) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 1130538760359821392) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3244417) (lf 8781532981377116962864) (lf 44533509398537)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 1107970729612066824) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 9002749773083725561864) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 172041) (lf 954852741804097566) (lf 172041) (lf 172041)) (node (lf 9076626847213796245654) (lf 9371900839435329765406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 1130531059751780372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 6789077436038792790028) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952352403462) (lf 1135007169977540662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 139649654702126) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 828759096714264624) (lf 15101305037) (lf 15101305037)) (node (lf 3490065) (lf 6789077440436839301140) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 6125057704176870785044) (lf 90119)) (node (lf 1035927981531652258) (lf 918839882200670272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228309039) (lf 7822284277342989189172) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997))) (node (node (lf 598025) (lf 3539277) (lf 7305658340891777351716) (lf 598025)) (node (lf 8707709976289488437388) (lf 16913031292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 9298113886230101524552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1130537662458789992) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605734408) (lf 94568939094032) (lf 8707755012281399296048) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 8264925057125391384604) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 1130484879725854732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182190) (lf 8560036922513145774088) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 253979) (lf 1008913529518686238) (lf 253979) (lf 253979)) (node (lf 3825655861) (lf 138549069316126) (lf 3825655861) (lf 3825655861)) (node (lf 7986667591) (lf 1130537656821645332) (lf 7986667591) (lf 7986667591)) (node (lf 16443580601) (lf 6493992581253686394892) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597587) (lf 3162407) (lf 8560081965106489327636) (lf 1597587)) (node (lf 7046832165) (lf 918844280247222339) (lf 7046832165) (lf 7046832165)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1130512370469748792) (lf 17114587351) (lf 17114587351))) (node (node (lf 24740957921293) (lf 3318163) (lf 8560118002699601379364) (lf 24740957921293)) (node (lf 97318524510375) (lf 918828887084204048) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 8265105231896812109908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 6789032397843495747592) (lf 7986798663) (lf 7986798663))) (node (node (lf 5704687637) (lf 123156241842192) (lf 9076861034940148318264) (lf 5704687637)) (node (lf 101716973625493) (lf 7822320292945868685340) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 1130531059214909452) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 1008900885470511148) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007677) (lf 8265006130714777223212) (lf 1007677) (lf 1007677)) (node (lf 5839167561) (lf 1130533258909286422) (lf 5839167561) (lf 5839167561)) (node (lf 114852565098911132447113276) (lf 8560081960708442816524) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 7231862349700968775702) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 13691805772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 1044942876092203076) (lf 876647) (lf 876647))) (node (node (lf 918828892453707914) (lf 3211631) (lf 8781587017975575740452) (lf 918828892453707914)) (node (lf 8781505959783715618958) (lf 12885426192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 936859236700815496) (lf 1130481580922486792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 6124985639985762959368) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080563219) (lf 819744752848519196) (lf 9076843028238220197958) (lf 2080563219)) (node (lf 65424767508503) (lf 7895981169550786134046) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396644407632368042000) (lf 891797947900542990) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443547861) (lf 9076689871766028861448) (lf 16443547861) (lf 16443547861))) (node (node (lf 15101075613) (lf 1135002774548742190) (lf 15101075613) (lf 15101075613)) (node (lf 2056371) (lf 7379508373079091216430) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 8523849825) (lf 7674512145478718750734) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 8560081966206000955414) (lf 9597689991)) (node (lf 95119232770189) (lf 14362001475) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3187075) (lf 9076861025044543668262) (lf 11745353871)) (node (lf 11879694508) (lf 14362001424) (lf 11879694508) (lf 11879694508)) (node (lf 59928551661581) (lf 1130512367248523272) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 7674521149379438624776) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 963870386419851410) (lf 774708756708950046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802102669479) (lf 7527136360068471586846) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433429) (lf 792718756500865044) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 5534689831825006821388) (lf 16577880247) (lf 16577880247))) (node (node (lf 99517413499013) (lf 918834390481076278) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 7896125293534955274286) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 6789149494732342476814) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 7305649324896429572116) (lf 1138821)) (node (lf 3288653861) (lf 963875884313002048) (lf 3288653861) (lf 3288653861)) (node (lf 8523341871) (lf 7896107282434980642868) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1130531061630828592) (lf 1826911) (lf 1826911))) (node (node (lf 109960357789828) (lf 3424597) (lf 6789194542823244169252) (lf 109960357789828)) (node (lf 26941189316623) (lf 1144052854756982908) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 138551887888456) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1130534364192292972) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013707411) (lf 100066497314832) (lf 8781695110963702595632) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 7379508363183486566428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 6789194527430081380360) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 1269899) (lf 1269899)) (node (lf 466999) (lf 7527055302971760164908) (lf 466999) (lf 466999)) (node (lf 103367511432038389123694614) (lf 1130494776001740822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306679992) (lf 7674584201973245181964) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 3825606665) (lf 13423108168) (lf 3825606665) (lf 3825606665)) (node (lf 12953575601) (lf 139650057355316) (lf 12953575601) (lf 12953575601)) (node (lf 17114587295) (lf 1130531062167699512) (lf 17114587295) (lf 17114587295))) (node (node (lf 80999653353768227677749252) (lf 3228003) (lf 9076626836764408348708) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 864786790262095888) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047028745) (lf 138552693194836) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 8707493781512778776584) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283283) (lf 1597456) (lf 8781541999571487998020) (lf 117110136283283)) (node (lf 134702859460757) (lf 112160655638556) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071978771065159822) (lf 1098963530625744908) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13724936101522781798484) (lf 9076626821371245559816) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551816850382935736334) (lf 1135001675037114412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 109962706092076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 712777) (lf 1130494776941264932) (lf 712777) (lf 712777)) (node (lf 1139548161054703804) (lf 7674674273965792755724) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 8707601875600417259542) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1144026463994478659) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926090784102505085681668) (lf 9298167919530025418806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1071964473856475204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603766799) (lf 3178869) (lf 9076861023945032040484) (lf 25840603766799)) (node (lf 35737416622125) (lf 1008916274136809488) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249731208) (lf 1130485978969063432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838921751) (lf 918820090991370268) (lf 8707908152260916215888) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 7379508364282998194206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 1044920335231418382) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664330421) (lf 9076734907762302648328) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123158188507292) (lf 900818892459933748) (lf 123158188507292) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 7379517380278345973806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 792724804284579878) (lf 1810587) (lf 1810587)) (node (lf 211114689265760) (lf 7674521152677973508110) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 8707691947592964833302) (lf 10134610055)) (node (lf 130304007577765) (lf 1144031964036055126) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1130531063778312272) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3473789) (lf 8781478938181588418608) (lf 44531361898509)) (node (lf 1466419) (lf 17046683664) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 1130531058946473992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 9076473698983914684424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675913) (lf 810734798842003486) (lf 1543675913) (lf 1543675913)) (node (lf 135801968418967) (lf 7896107270340352737310) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 1130504671472320532) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 7231790286609372577804) (lf 16577781975) (lf 16577781975))) (node (node (lf 810742502000967812) (lf 963870386754863158) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 8560081961807954444302) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 9002749779680795328532) (lf 1138823)) (node (lf 3825606695) (lf 12886237248) (lf 3825606695) (lf 3825606695)) (node (lf 12953575583) (lf 7822338320538517733428) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 1130534360165761072) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 3178841) (lf 8560081973902582349860) (lf 1006739467)) (node (lf 61026049810471) (lf 954848888546885648) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453641) (lf 116561923440716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1130538762238869612) (lf 1892455) (lf 1892455))) (node (node (lf 14161436819) (lf 109962102112272) (lf 9002893914660080746552) (lf 14161436819)) (node (lf 101716973740197) (lf 7822239228152575868956) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415695) (lf 1130504670935449612) (lf 14027415695) (lf 14027415695)) (node (lf 1144045712696983726) (lf 8560081958509419560968) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164998020038606868) (lf 878297596391964716) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532537) (lf 7527082324569524437036) (lf 532537) (lf 532537)) (node (lf 135804653068487) (lf 882790749182656534) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 9076536751577721241612) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 9076689878363098628116) (lf 4630683653)) (node (lf 10920940896786848186376) (lf 1144024264971190339) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 869299194305118384) (lf 7822284278442500816950) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321745) (lf 1130534360702631992) (lf 6510321745) (lf 6510321745))) (node (node (lf 95118293049483) (lf 3228009) (lf 8707745998485074772004) (lf 95118293049483)) (node (lf 131403384971431) (lf 11677319184) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035271) (lf 138552827412566) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 6493893499862860808200) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283269) (lf 139646432993296) (lf 9002947964452679057476) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 116558702215196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 1130493675953225742) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936101521842143284) (lf 8707745983091911983112) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12819095703) (lf 864786796906020910) (lf 12819095703) (lf 12819095703)) (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 794697) (lf 1130504672546062372) (lf 794697) (lf 794697)) (node (lf 2089087) (lf 7674737324360576057356) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 6494001593950499291158) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 14227767363) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1107993270875504708) (lf 1876131) (lf 1876131))) (node (node (lf 9961448981879765196810) (lf 3309941) (lf 8560081975002093977638) (lf 9961448981879765196810)) (node (lf 35737416622097) (lf 954875276826345488) (lf 35737416622097) (lf 35737416622097)) (node (lf 1925323) (lf 1130494775062216712) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 963859940924637212) (lf 9076870070726705397868) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 7084369466302363254814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 9003074032256896827400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 9371765740242601426990) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 7231862345302922264590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 8560181045397803286550) (lf 13355901063)) (node (lf 103915460010125) (lf 15033172035) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736542807803314182) (lf 138551351017536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 1130534362313244752) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3506559) (lf 7674728336952530599984) (lf 26939175837705)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 1130534357481406472) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 7674584199774221926408) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 188425) (lf 900806791725080606) (lf 188425) (lf 188425)) (node (lf 7010591510958326464662) (lf 112160789856286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 936833944576983060) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 8707529812508821061644) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 12215148598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 123156980039726) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1130538757541249062) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 6051207677487115059220) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 9002758786880050085908) (lf 1204363)) (node (lf 7046897703) (lf 1135012667535679552) (lf 7046897703) (lf 7046897703)) (node (lf 17114325175) (lf 116560312827956) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 1130538758212337712) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 9076590807967389319204) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 963857187447488528) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416069) (lf 123158993305676) (lf 5436416069) (lf 5436416069)) (node (lf 7047274535) (lf 5460866824533992112136) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465171) (lf 116559171977232) (lf 9076689898154307928120) (lf 29139004465171)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040730767) (lf 1130512367516958732) (lf 16040730767) (lf 16040730767)) (node (lf 16443662547) (lf 9076590792574226530312) (lf 16443662547) (lf 16443662547))) (node (node (lf 12684861589) (lf 918828892922937388) (lf 12684861589) (lf 12684861589)) (node (lf 12953526453) (lf 7896026213243641315372) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 1130517865746268182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 6789194529629104635916) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 9076861015148939018260) (lf 11074084997)) (node (lf 11611234443) (lf 1008918479804039244) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 109963377180726) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 891820488761327684) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552966797) (lf 3260781) (lf 8560181053094384680996) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 12080021520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 139654889193596) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7674485120582419595272) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087049461892) (lf 878296495806578716) (lf 8560226107782356140102) (lf 954862087049461892)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 1513262256791060552) (lf 1130500273023090702) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 7674737322161552801800) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 1008901984982138926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 9298167914032467279916) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 936838892849070116) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678910) (lf 5534689832924518449166) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 6789194535126662774806) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 1144030864524427348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111478853765) (lf 9371846814931498893376) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1044943975603830854) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3252619) (lf 8560118003799113007142) (lf 11745222795)) (node (lf 4362477585) (lf 963886874261880848) (lf 4362477585) (lf 4362477585)) (node (lf 44535388921869) (lf 1130504670667014152) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792478797) (lf 6493929528659879837704) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782210711) (lf 1134996726765027356) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 100066161770526) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 738675560972320788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086115580952630) (lf 6493893502061884063756) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 7527172397661583638574) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 8781388847497343172622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73733) (lf 3375437) (lf 9076897045045469675542) (lf 73733)) (node (lf 8707709976289488486564) (lf 1144037461594194016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 9298077857433082495048) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035244958226898321416) (lf 89620666875920) (lf 9002893910262034235440) (lf 10035244958226898321416)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 1130538755527983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 6494001586253917896712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 466965) (lf 954849988058832926) (lf 466965) (lf 466965)) (node (lf 9076653869361651826838) (lf 8265105202209998159902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1062934734143586324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 7231799293808627335180) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 7084369478396991160372) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 1130504673351368752) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 7305586274501646270484) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548875) (lf 3391773) (lf 6493992585651732906004) (lf 548875)) (node (lf 1035923583015338118) (lf 954868685058244672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 936845489918836784) (lf 16980353229) (lf 16980353229))) (node (node (lf 9195012228) (lf 3178833) (lf 7674593222366639472676) (lf 9195012228)) (node (lf 1433647) (lf 17046986878) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9371900862525073948744) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1108013062084804712) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 107213926793232) (lf 8781541988576371720240) (lf 1204243)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 698140415009931276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 8707610875103090622472) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286299) (lf 10940039198) (lf 1286299) (lf 1286299)) (node (lf 3825655861) (lf 139648580960286) (lf 3825655861) (lf 3825655861)) (node (lf 5839052823) (lf 1107970730417373204) (lf 5839052823) (lf 5839052823)) (node (lf 16510779624) (lf 6789140486433576091660) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8707655917696434176020) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 918844288233209928) (lf 3825508361) (lf 3825508361)) (node (lf 4362543153) (lf 9298167918430513791028) (lf 4362543153) (lf 4362543153)) (node (lf 14967038111) (lf 936849887965347896) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143965709) (lf 3514795) (lf 8707691955289546227748) (lf 42333143965709)) (node (lf 97318524510351) (lf 954857684640038928) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047094345) (lf 117661971955796) (lf 7047094345) (lf 7047094345)) (node (lf 7986798631) (lf 7231754255613330292744) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 123151745310736) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065159878) (lf 1062934733606715404) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 11544059948) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 712789) (lf 1071941933532561430) (lf 712789) (lf 712789)) (node (lf 139104664527069) (lf 8707655913298387664908) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 7305649325995941199894) (lf 11074183301)) (node (lf 1417261) (lf 1135019267223158860) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1130531062973005892) (lf 942183) (lf 942183))) (node (node (lf 7527046286980775231620) (lf 3244399) (lf 9002947946860493013028) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 918844280247222288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 698139315229851656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 6493920521460625080328) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838659603) (lf 819740898585133084) (lf 9076861042636729712710) (lf 5838659603)) (node (lf 30239992635415) (lf 94568603549726) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 1130512367651176462) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 8560226073697495678984) (lf 16443547829) (lf 16443547829))) (node (node (lf 12886196380) (lf 1144009973803499566) (lf 12886196380) (lf 12886196380)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1071946881670430756) (lf 1810643) (lf 1810643)) (node (lf 8523849793) (lf 6051207674188580175886) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 9002803823975835500566) (lf 10134560903)) (node (lf 130303739125925) (lf 14362894422) (lf 130303739125925) (lf 130303739125925)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1130537660177088582) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3219847) (lf 7674674293757002055728) (lf 783713206178758790)) (node (lf 105564995961004) (lf 1144031961552699408) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 936833943771676680) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 8559964864919107715080) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 8265006123018195828766) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 1130500273425743892) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 6051198665889813790732) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229502117) (lf 918834384642531382) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 8265060175009817395246) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1062940781927301158) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 6789194530728616263694) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7674584206371291693076) (lf 1204357)) (node (lf 3825524773) (lf 963875879145463872) (lf 3825524773) (lf 3825524773)) (node (lf 8523341855) (lf 109963242962996) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1062946279485440048) (lf 6510338135) (lf 6510338135))) (node (node (lf 13422895238) (lf 3408215) (lf 7231916400593078714404) (lf 13422895238)) (node (lf 61026184060967) (lf 1144052852273938499) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 139651399532616) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1099008061853302892) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 105564055535632) (lf 9076861030542101807152) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7822230220953321111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 792718755963994124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 7231916385199915925512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 1144003926154002462) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 792718756635082774) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510681272) (lf 8560027917512914272268) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 7046897713) (lf 13422362691) (lf 7046897713) (lf 7046897713)) (node (lf 12953559225) (lf 9372080995515052818484) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 1062950677531951160) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 7305793448880598712356) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 900815587817930768) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614661) (lf 139652204838996) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 9076428662987640897544) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 138549404860432) (lf 9076689904751377694788) (lf 99516339626117)) (node (lf 134702322458773) (lf 9298077833243826683932) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065127054) (lf 698139315632504846) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13724936101522781798452) (lf 7305793433487435923464) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10551960982613777399830) (lf 1144008874291871788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 7822338316140471222316) (lf 1564861) (lf 1564861)) (node (lf 6510256201) (lf 792723704772952100) (lf 6510256201) (lf 6510256201)) (node (lf 1139548161054572732) (lf 8707691942095406694412) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8781388851895389683734) (lf 1105927)) (node (lf 59926672416805) (lf 963886874261880899) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1130534361507938372) (lf 1892581) (lf 1892581))) (node (node (lf 81604190059559036492267526) (lf 3195253) (lf 6789194543922755797030) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 13422362640) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679563) (lf 738675560167014408) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 8559955857719852957704) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 9076843033735778336848) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 7896017198347805163550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 1130531059349127182) (lf 123159329734856) (lf 123159329734856)) (node (lf 134705544077493) (lf 8707908112678497615880) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15033958558) (lf 918833290969448500) (lf 15033958558) (lf 15033958558)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1130500274633703462) (lf 1827027) (lf 1827027)) (node (lf 1729451534465105984) (lf 6125057700878335901710) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 8781478923887937257494) (lf 11208351879)) (node (lf 103915728511117) (lf 1144031961552699459) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 9298122889031309770816) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1062963871671484496) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 3539325) (lf 9002839867066505691184) (lf 26939175854089)) (node (lf 3691421747) (lf 7895918118056491204636) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 1062934733338279944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 6125057697579801018376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825393685) (lf 819744752982736926) (lf 3825393685) (lf 3825393685)) (node (lf 105015642742935) (lf 109961766567966) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 882790749048438804) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 7305577262904345001996) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026919682631049378) (lf 963870381587324982) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058205) (lf 9298113871936450363438) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1098969578946330662) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 7674674275065304383502) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 9076536755975767752724) (lf 1204359)) (node (lf 3288653833) (lf 12885450816) (lf 3288653833) (lf 3288653833)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1098975076504469552) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3211609) (lf 8707655926492527198244) (lf 9597722763)) (node (lf 61026049810447) (lf 10469212176) (lf 61026049810447) (lf 61026049810447)) (node (lf 7047028807) (lf 9298113888429124780108) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 109964249595920) (lf 8560181064089500958776) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 8264961085922410414108) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966988999) (lf 882790748511567884) (lf 14966988999) (lf 14966988999)) (node (lf 1990771) (lf 8707655911099364409352) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606860) (lf 810742501865848876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 7822230229749414133804) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130511268676403222) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 6494001588452941152268) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 8707800032884510294036) (lf 4630814725)) (node (lf 1400875) (lf 954875282128011340) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 794705) (lf 1130537659237564472) (lf 794705) (lf 794705))) (node (node (lf 112711552835723) (lf 3309929) (lf 8781532974780047196196) (lf 112711552835723)) (node (lf 131403384971407) (lf 1135002771930857488) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614601) (lf 139652339056726) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 6789041405042750504968) (lf 16040911015) (lf 16040911015))) (node (node (lf 810733704834072708) (lf 734173611149213724) (lf 8707908145663846449220) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 747682759824424974) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549875) (lf 8781532959386884407304) (lf 16980549875) (lf 16980549875))) (node (node (lf 14966579351) (lf 918829992434565166) (lf 14966579351) (lf 14966579351)) (node (lf 2056381) (lf 116559775957036) (lf 2056381) (lf 2056381)) (node (lf 1549291054145634376) (lf 882795697320525860) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8523800687) (lf 8707800028486463782924) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 6789149499130388987926) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 14228676692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 7822320312737077985344) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879765196806) (lf 3162487) (lf 8707655927592038826022) (lf 9961448981879765196806)) (node (lf 4362477613) (lf 963882476215304208) (lf 4362477613) (lf 4362477613)) (node (lf 1663115) (lf 792718755695558664) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 9076464691784659927048) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 963856087936163868) (lf 9076897092324469669996) (lf 118209782145171)) (node (lf 101717107957927) (lf 7379517371482252951582) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 1098963530759962638) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390102) (lf 9076861008551869251592) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7379562416274619760686) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 7305649321597894688782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 9002902903167637831702) (lf 13356032135)) (node (lf 130303739076749) (lf 15033983072) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 139650862661696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130537660848177232) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3178881) (lf 8560172052492199690288) (lf 44531361882121)) (node (lf 12282388627) (lf 7379472334386467536924) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 1098963530357309448) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 8560027915313891016712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 466967) (lf 918823944785068062) (lf 466967) (lf 466967)) (node (lf 9076653869361651925158) (lf 9298077834343338311710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 1130517865612050452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 6051207673089068548108) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 12214362166) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 9298167915131978907694) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 828759092217905179) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 6124994653782087483412) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 6789194534027151147028) (lf 1335435)) (node (lf 7046750217) (lf 1144019869408149568) (lf 7046750217) (lf 7046750217)) (node (lf 12819226783) (lf 9371900851529957670964) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 882806692436803640) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3440987) (lf 7231952429390097743908) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 10603446288) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874309) (lf 9298167931624653324364) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 5534653800828964536328) (lf 7986864231) (lf 7986864231))) (node (node (lf 46731190509587) (lf 116553870237712) (lf 8707800052675719594040) (lf 46731190509587)) (node (lf 134702322573461) (lf 7822284264148849655836) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040681671) (lf 936833944040112140) (lf 16040681671) (lf 16040681671)) (node (lf 16443662515) (lf 7231952413996934955016) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832345237) (lf 918841537910636588) (lf 14832345237) (lf 14832345237)) (node (lf 105565532897460) (lf 8264961094718503436332) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108003719927611542) (lf 1044920335768289302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 7231916387398939181068) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 15772000427) (lf 13690830883) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 9371846809433940754486) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877))) (node (node (lf 774704907278172292) (lf 3309933) (lf 9076689887159191650340) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 12214255632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 698134917183275016) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 9076437670186895654920) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 8707800060372300988486) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 9371954881531346681884) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632368042000) (lf 828747553117241358) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549861) (lf 8560181037701221892104) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953313437) (lf 1008913530592428078) (lf 12953313437) (lf 12953313437)) (node (lf 2056383) (lf 9371954890327439704108) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 1130517866685792292) (lf 1007711) (lf 1007711)) (node (lf 1148555360443547838) (lf 6051198666989325418510) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 7231916392896497319958) (lf 2617434119)) (node (lf 97318390292645) (lf 1144030862041055299) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3277175) (lf 8707691956389057855526) (lf 96217938911367)) (node (lf 11215908654132681342992) (lf 14227767312) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928820162629) (lf 882790748243132424) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 6789077433839769534472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 1134992876326379548) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091735) (lf 9297978755151535980574) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (node (lf 113039213249465437307715638) (lf 6789041407241773760524) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 7896107279136445759534) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 936839992360697894) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 9002749776382260445198) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139273) (lf 3391821) (lf 6494001601647080685604) (lf 139273)) (node (lf 8707655931444491223180) (lf 1144037463741677664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 9371864833728054919240) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389073414974177288) (lf 85766403489808) (lf 9076680886557006659632) (lf 10035389073414974177288)) (node (lf 29140480991253) (lf 94568469331996) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 698136016963354636) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 6789149491433807593480) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 466953) (lf 963859941058854942) (lf 466953) (lf 466953)) (node (lf 9076653868811560468630) (lf 117658348077086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1130533258775068692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 7674521151578461880332) (lf 16577896681) (lf 16577896681))) (node (node (lf 127005875364007) (lf 1144014369366499382) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592303) (lf 8264961099116549947444) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 882802294390292528) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 7674521155976508391444) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p38427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f763ee886c91af239446b52ada55a1cba953c6af088236fc3c190a3043608b4843909303b20824103928f0ee21d9415284850d8e4a9c334472fa18642ec02b817f21461e0c3c292992192431c84386a52522161438c87a110e621e447388a5119e2384396872f0eb6157c2b0856505fa0d24858900f2092012492352b990e648b295bc19b02714a663589298a56b007406352b38d9e1be2958c36504114abe21b802d08a14ab6357817f2532428a955c7fb10254aa612183cca54f135436c475d834a04fa3acc75d0c8e1d62952c02d24f14a8e0b99048a5431ac48f4529f8d624a760ec8208a53746c48075299a3d24a5e0ba9048a52b05fc8515293833601043e0529188721a942c28476a51f0abc8f3528da1260abc103528b8e321d6a137c26f04c20f32944d19510e54a1e194813ca4fb21e493e86c2a49349244325285914a20ac0fd9283850e0ba2940c65f0e2949fe1398503018549f645288b6a4f748644585279886e19e42b08450a4ef216443d8474a43b067437f4473887211ca2d0c441096648722cfc59f0b9e168293ac5530b3949ce38d868d0cd149c62b18450a4df01a404448a9887e22a2936c433038d49ae352858b08ed49a60db924c86fb1ae4035848486f70dec1dc837ca4cf00e4920526580b202540045263807a4986035808ca4bf23743f8525d801e002c0b0525b8016058a3fec8c90ff90cee3b4876b02c90cde19d83b1066d4966311847b0b31464e03b919291b319343ab88ab11ce23628d2c421234905a601c8087002a030a0b2c169002e05922b8c76b0ae1495e0eb804303d9495626785288dff042c09b46fb8dfe194437d48ed91da20d64658834a4a708e415052518ada17821b0c097017d0d6e1b0835b0799082e20d841f0415493e20c8374a49b042c0b1524b8c9e194438a4b2b81522caa924c8e510e211d2923c10b027949160998334a487025c0735241812e030a91fc1d9247b1aec10544ef882613ba425c8e3109548ee04b80c0a47306340c380c0a46f1554393523590e648ce47388cea463076c11e8026a45f0064334522d8d5211d621c847491a72324469522b85e20f32914c0490271489e0ec86b70cd148960868136a4471adc0348206907b237441e5221a432221a90fc23b0579361671b83031b092236471888ca43b00fc235521b8cd21e6c39085e0889f10dc2274471887211c290cc8e510e1485e2e685df0a0d48560338088a41f1e6c9075213886e19c424f844ea423098c1e6520f8e3a1782906c23b0136039a3a6c74d0f5d1f060858138819318b421187c0818b031400680c8820314e4080520b8c02115428347798f3218943bc87bea41306142038149035d481e20b87990ec21efa3d8c799082e187c3df86b307d617f43d886cf23f516ee30f920289df08ec17082c289d313a42dd84eea40b1e5c30187410f65480e3cc84170f8148066388cbb0f8e32e28ffc6070f6147f626a879d0c521c1c3e083bb0db147ee3cb87af0f621c6c3438668827704ec0078140a3f3075c01e868f064e07ca048c0910016023a8fbc067011d47d60248466a3e7156c28d859a8faf00243eb87d4a3e31e643b087bf0b9e1c9a400c8e3100147be21087c2a3db1a0c23251eb8d0a1b228f4c1d906c608222b8c41d0f7915ae2b585710bc1479e0ec86b1040d47961f481c8a3af06cc8eb816902c61064153811102260f342908523086217848f1c1cf0bfe071a8f0c2f90799477e3a4878ca3bb110425a86af0909476e1788376a3af06cc8eb80e6a3b3012409e51d7803a058a8eac10b02cd1f0e3cc87c2a39f10fc8e751d3887e075c0258026a3a3154c2f051cf88da151c23544ff8d1213fc2324d558c021782461c8e511851f763ee88d48a2f144428b85910bc1354e6aa8d530bc14736348804b08d1472e452886ca39306cc0b0801d01cd208e08683cc8fc31f84411409d831a02728e3c2ab054a0f328e2c0a701522bfa44cc8c91131470e35a86bd057d47062fd84cf0a92141a8dfc7c5178146ee28d91baa37b1e643e051bb8a320b0a8dcc79904161adc35d87c2a36f1aec10451b583b2082a8d9c11102c146c60858160a35f039416151ad826204ac01351ab9c0e146c70151a981ca08ec16151a78c0215e28d2c7990c521c4c3e051a383b21af410551a18bf61534283519f87ce10d28cec1c116e9466e43487eb91ba1faa45dc8dd117546660e18b7491f7237447d51978f2e1ec28cac8e710cd464e35e8208a32322ec46e8868906723ac419518f87ce45fa8c6c86711ce225a8c5c84311c620228b1c64d22c621923dec7990f79462643388e71165461e11d82bea30b0e841a7518386fe0f04163518183b607741e6517f84760a028becacf05b62eb28bdc2dd159d45e63cb83f50de61eca8b6c3fd22d91f8e3f187f90201201e42e87fb91d6201a3f2c7e50ff545de187885d108323ac4205175888611142f04917922e2454013517385e245c611d83ed079945be0c185f703292f361ff83fd179945b6177834e91531a34235482591ca20923e9c7d31152193241dc8cb107520e64798838a2d7042c01351698aa615ea474c8eb11d1459e42d881191e6204240cc8a7103123c647988f0a2cb0fb413e516391ca22a28b0c7e51019457e0c180a5032e04048aec80711d61fd28adc6d9078e17828acc4d50a4d) (ReplayFast.packedGroup 6 0x1fc677a808f0466428c10f9087252e023c77a821f210e076411990a3217610e434d849b11c2160c23b887511ba1fc47c6900f02ea01fc824836300e646c40d9820303563f6414380d69f1b3bd4047821f210e076411990a325fe424c9859303209123860478ef52176126c10f908703b208cc85192ff212623841b1807304064a6443a88dd0fe24bfc849808f1dea087c843807303b208cc851836304060ab47ec82ab050e36fc6de816502ce06ac00e800f0222035c8e380e91f1a09bc0d080bea62307641b286bb04094c3e2678526a61b0764104820706ae471a0a0c323033a0502985c16d1de9213e0ec884ea4e310dc3389270a61306ac0e65307900e10a28f7c43923dd494626a86f48ae715cc928530587de0742228c43708a14c0e1b1807323d2080c35b82ad0a5548f603981d906e648f294cc2af25314c0634d8474a5ff3bd4118808ea52f430494b52fd833604da860c1d921814bd606e8026a56317e431e51ef8b0e11da8c9c05523de0764843489f83b20d948c948918b862244471889ea3df01540299087209243061b19192909f1aec95845818da21782235c71323dd023e2c08487109e4bd4824807508d6023c77a446ba18236f46df8581090e213c22086af25ea412403a84a3216212142c8862308d54bd64278581090e05c480781751dea4afe03592e888d71a0c23545958b2a4afa235c46b02f6403a291c5230bc1432622080750b2e121246ac6010af511ae024846b08d215cc297484fa18242ec21c884f009e4bf477a806700d2412484386a911aa428c3c187852192431c2c3834925e9235697e88d51de94bd638c875b25ea237a97ed0bb0932160246ac8d5109d4bee21281c6909f42ec2c08487109d14be26785e08a5714ac2e8852ea5f319e42b38732a5ef06ac0b1484f8932122c77a884f21614bd6464887708f11fb647287ec918f237446352a784a219d427292cca547024c06950c58366058a427c03f01111d5e479884f075916062c0875700ea01ac470d04902ea3bd244bc43305d51d5e2c0804f218242ec44b875700ce01a482490870d521e0c3c290c9218e161c948871906924a9a3abd0c10b02225c85d8dbf1b7a3bd495190870d521e0c3c290c9218e22ac2c2871910f22294470875b0eae0cf43db90c5042e424c0bd900f062f10cc1cf831706460ba415882a907994bce8f181cf25d7187431e52a39dea01cc94b529fa5be430a44bd0a3112e235603381772091225e44b8ef4919f04e422a80c0912f428c95180730436421a433c67f25651cbe31f84748b031cbc77a90c10b02110435784b9090a160c46787830f0a43248638719253e4a840469087007e00ec97986a72162403c43688670ac619e445288e711aa238444b872d25ea1d5a94fd049011a00ec0b8900e919f12e4975489583b2464a438c77106f516063978ef5218242ec2c087830f0a432486386a50b0a1c6494f90492542421c031929110e621e443888e7114a239443388cf11c222543ab92f3011a12fc85886790ac21cb497ac7c50b6d4bce014803f24f242c294fc6a5087201849358879114a23843ad833d06924a7c8434581a5e6428a2bec57d0b8e1602979c17d25e3403c977c03b010d4b8e04a92e2a5db190c3ad52eba5ce428a974c03b01114b9e046803b02fa403a932c3e704f51f7e3b8859e819f033c43a47dba51249e2067c8dd0fe2033a3eac6a900c6075421c8095051a49943ef87db0faa216445288e710f620ac3f7847703f6053c06752e5887e11aa971d2df25214b8623a92df81a64b7692f8874a5b7175c2e88598a573219c473806325714b6601c8086a5af0ecc15e52d580720222397c07f0e5d4b4e2eb8598a58310fc02292c0a54f21e4953875aa5a30a1c38152cf86460c5c1e652cd8d9a1b928b1c6cd22c54b2e0cd80c0a59310cc17452c78336071a962c2ad23cd4b0e32d865d004d4b0628184688a03140427b85e0a57f163c2f052bb83660592956c6230bc14a8e95190a2a5371a843815299a18a430e3508474915f066c02080c08e5f4304397863f0c8619ac95690c9115e430c0bf90a30f0a4a6486390870cf20154858929b0d5e1aac85d90c5252216143db92baa537085c84980550d9212c485d92910b0a21e443a88a511ba23843f8875b0eae0cf40fc83490f6a1edc82490c50d9e4a6a93bd27710594aee43c92a70ead4a563b08668915f19cc8638785252922ae02b929086e31c7c1e6436b86d60dc41e6472fa1821cbc33f92ad219205fc8518785218e1c6494c908703aa1a9c10b9093115e42c445590bb0d5e12c436448aba55a43240bf90a32532421c35380550f0a431c38c92910b0a22ac43c86ab114a431447087b70ead22be6df8dbd086e00b493c8561257605d4436879f2092229445788d50c9a1ccc36582fd0dee09c41318433073e0d641af83cc91574ab40bf90a32532421c10b909321921a9c02a81d50f0a431c38c843925221614439887910ea239c45288dd115623843f8864d0eae1d6c36587b50f6e0cf40fc8349218a412494dc71505663f6406b81ab02f64a6a956c7832529484647388ab0c991ea637a86f90f5248423afc6a5087249ac2c588790ebe4a9e45288e08e5f430c39786af254e432495690870436428c3c290c70e321e8495d90b1257b12c434186c8a57700b42b092790e5a)) (q (ReplayFast.packedGroup 6 0x10dc9bc92f70abe158c3f39011015e00ec0c787c0a6f310dc076809509c24bdc9bc5389810e00ec338869d043a40244319387a32a4e1645986c2a6f700d404a84e126f54e0e7c392a126794e0642b8804a6ff42cc10e909ea6fb025401984e126f64bbc808537b886e04242b187d126f321942265377a5de4dd68059044a5ef1fb43e880d1020e4bda9b9c17720954dc69428f66a6df05f47df536da3c618f40e7536b8bf215e29b4c1ab01a136f60698dbd08994d9e0bb817120114cae82390451eee017404a84e12656034a9b2d2210a81402e0b8900aa50b00cc942528b8f063f841a4928aa6c719e422853618c6e14fa5abcb5716da052461d4b57829a052c5ab535f82e2401a9aec58921394d6e315841b0379002600480d2a6b300fc9abc68308d14d5633987a10e694d4e34e86a921794d46821903f042a41029a7c58520a54d3681f904b043241029a5c1d90d6e4a74013934985ee045a8afd15f214a420410c908c8013497c0045347a51211da9a2c56318f14d0e2678506a6831a6c924533f80d2456a85fc5870b1242fa99ec033250a14fc99dc88b10d14ce62c38f76a66f1a2494c53358aea22a2999c06b11c94cc631681bca65f187c31e44d389a602726ddcdb91b7617828c1c419230518fe02e9319265a3e343588207050e035c3f7925f232a21d423a863f0d4a42e47ca84e1089d4cb602e8f8321064b1404a80d126571fbc92f919510ea1cbe397844ea65319fc364532381e603b47c2531d8fa221928b6d16d21414c6602e91ed10ea497c06880d7012a0a347c252e7a17a421410c9090a58b3e0c2709082a543427c2708f86a51b1a6c23a92210a854a162709212a4e71e4438d878ea4d700bc2b184e1089949a63448468a46f00bc3eb522d8efa1c6c3c8522382fa404290ec17d200d47fe0be900ca393173c2eb8528a3733e347f0516da12208bc85e515fa2be425410a9088a2bf0874117907ea2b70abc479c6b7040d238e2e288e291d70cf40b248e78d7a1212472c6af0909238e2e485288f531a1c3d447d581d61f5246fc3df22bd1d7e030875e91bb01b48e448cb83b246e2464c79d22b521b621f886c915b019404348a78d561b22452c43f24e5228e21c926a8e9b1e5c3a647b18f6216ea0cac183032906b60c281ac836306140d847a58f261e920f1c1d303c5065e0c181968333060c0cc4191830606420c9c1830325112e21b844a889b10dc2264453886e114a450c38322d906be0c281ae83f707540fd4477887211da3dcc7950f7111e621c847890c7128498e481b90c6206a407c863101d220e45388829007229c4014879914a21e2440c8cb110120be465882e8ff3232c3fc484391c6210a42ac8eb10a91f6647587d890ff23ac43f485791e6215a423c8f3108d227646488de9117237444547e991ce1fa23e8c8e50fa11936456864c8b87228c2e1489b9142170a42bc89b0b85215644e85c2875b215c1d6485390a60eb2428c85507591f6642883ac80131f6400447d18fa20022861c05d218547de03392d886fb11041be48ab893222aa105c1d9041547d63cd9236a3db018c91651e98f2e47fa8ebc43f23e913fe21f84fea39b10fc8f651b780e647a28d1c6b123d5045e0c581168e4f1e6c393424583b609123ddc7990f751efe3cc87be840f0764103420583b208120d4c187035107d60eb81f483e7075c0f941ef83ae07ba0f8c1d703e1080e0ec820288cf10fc233446d887e11b236cc79d0db11ebe3cb87ae8f5b1e5c3d647ab8f2e1eaa242c44109090bee0ee82fa8abb11142ae41ed83ae07b20dec18903791ece3cb87b288d310fc2344465887e11927c6c0731f1911ae314846aa1931ae4864517980e64a82858c06f25891de620e877881931e6406450a380ee468a849c43f2399421e3039178a09301740318fce90db13ec23447f187820eec1bb408f90da1fc48248067011e1b0498c91f69fb3019c0d98fd9010d403e2a985989fb3003c0b14dbf865a4872436c7f12092019c220886d2182428c6df817d201e042c0ec803b004e1af423d84d7249a49a40d9928d0a5936fe3f890492182428c03392e69b7b1fb4432486da10e023c10c9093043a428c3f89223096642c4243904900ce36f46df847b236e4c8c807886d00b6475c7ec486d811e1a740ea931d10da10cc94253278c821c0a946c1d90fe24124033808f045e4a32992c31f07994c8e3f890c7209146de23d833d0fe24124142c067236d09fe13f83b305094bc62e4852ca1771f2461650498fe242ec03492f1209142ee824908702e2403c02f90bb0fe200ec990c06b010d49c62509270a5e305c4978531f812a034a98ec03524e14c6e36786f4a1771fc404786c12176412403380912633021c01f84c2a50f06d40b050c780764c5285dc08f2176125c34d84390fe21b042c3817102ee11dc80790a310f200ec4528091010e22dc26180170d8619bc8638575250d4c5e2438090a5831a24960531580ce021a8b9c41922e5488e04887f0901b20341d688a710ad082603481d924461adc15a82b904114c4e01d930b80d2021a42cc069109d20b642c882ca607107c0e7420984124bfe1ab83cca533133c285529780ca02228dbc167001e021a8c9c6b30d9e19a27c6c1d906e646da77ac7d710e523862eb85a28fe3023c77a823321461fc402b91932175) (q (ReplayFast.packedGroup 6 0x4142571c0910a7e12fc243805b011e47b44399195028e4214847904115c64c8c0b8817700724b64803908d002a005c0cd92cb026e04e426d83290abe426c33c844a95c7016c0a3808f0122121c84290410b0e11bc571453f8122121c02d808f23da21ec416887524be1aa402e81470a7e03cc14680d703f623ac0a4934c8a7f0244243805b011e47b490c88b10d52051c842934d0a7e4c8c01c92d9002a4254237848709864dec84b850325964d7a29fc1470122121c02d808f212a11bc842934d098600fc2c3848723da4864458887711321aa49bd90970d1218dc29f85b709b64e22842d1ed10e6075402e843900ce47dc99193191f0a06ac04a924d02c6401c083923691d723ac06b405b828e0244243808f00b641fc84280f3097201ac259908925b24bda806c54126764a12805c675012a00cc12880b12336113a02dc08f0122051c80592e7097e42bc848848700b63e2c01c91f725b2411c00a8017217a05c4806819b259604dc09c8601065247242bb405b851a03cc02d928aa017121c25c806b09664b64991900b04320a3402d90b31f1e4a2e04a84e1209b034c3f688870a81402e84a908f1f0a1a7484a92850fcf465445987e691d706ac47581fa9feb137c9094317a67615020a3c091090e023c18b84b9097e051c7e78fd71faa41243548ff51f8e161c23b8877113a05dc7efcfd325161e147ef4ff5a3ee4c547ad8029007613847df85632572113229fd1ed244214fa0a3c091062e12fc25c8487011e051c842908300ba3fd481f858708e621cc43a87e924be222c0688f8300724b6400a817702e242048028433033607440e3938d01813fd603391f7262a3e0c007802901da058c0d5932c828f0c5c7fa814681a303b40684ff5811e0244243900b23da21dc44c88751116497c43987e9232a016c25f92a1209a03b47fa803b010e005400b93531eee4ce40bb8f870c6e16dc2af8561027a0ca47c94ff5811e016c048848723da21cc8ca87e910ea497c44588771132402c25f92a1209a03b495b8ff50b0e05c49b386370b6e15843c29014a09b023c04884b9090e0344826803b010e00549b4819b0182136c9b05369811e4ce4571504d812212e4243808f256e4e547facff5006a158c22684db09be05a4139904ca56f4dfc93552a190ea222c92f88730fd2465402d91f7262a00a401d9279256e03b495052b7a4f20344950cf671f26158c226878502fa4a82935cf7724d63fd2805c091090e023c8f68877113221d492f805b097e4da40768f8900724b648fb8017208a161c31b85b72016157c95b5369812212fc04784b926d241149cac58715c54da603391f7262a3e24007809526d2058a0a3c091062e12e40a3803923ee411c96c8015002e05dc850843302e240340cd8139018207440e386012727188431e538d8c424dde2fd863ca6a7066c05f8139018209cc300927f899e141285ed04702ee42820a3c091062e12e425f90af086e016c0ea8487011e3e2c07680950066138485e9047011e2b8c31b853f1112051c3eb50bd8066016c0ea8067262a00ec806856326f1404606b88cf829207ea068c0950066138406880af0a7e06ac0c788298c5e07223f3c6710d850c5e3f38091090e130c01f88291f9e3f6c7eb935320924c547e3858708ee21ec416821d1fa634d469981711f7e10cc29582e9050e07ec19e8316905302443f384c3007e121c04788292112421402e869b08ea4864458937b21164c5481f88cf01da3e0c139850302d1233e842858715c920a604887e7098600fc047935326ee20a485e8087002a005c033904b0b0e2b8c0768f8f02e2233c8084ae391c618dc9758ae2905300fc0488087002a005c0338828a02717f43d54829890e023c41480ed24fe4e340b8939323da161c43b9219113222c42db855f26f6404c09c91d903360ca49be8f92a7273e2c467900ca71b411c9c691ed0cda49f293fc637011d404e809927f1ecd20a6243808f10524e468f6938f90ea222c99e538d9eee49fc82648298866023c823863702e240344148f8b119f066c4674829812a20a49c58ae29053016c0a6814b01a2497c4149282a717238c97553898abe11b29bec66f0d854dde3f38091098600fc9bb90a5010e019c9b9537781221f9c261803f010e00549a98487011e087485091ed10ea486444588b126ee03b47c3927f214e4dee33686c2a6ef121c047933d8c6e150a3f3c091090e023c03584b30fce3f3c84492d91f0603b497bc63721063e0c962933c8fcf0244259806b090e023c3f38fdb1faa1a7433892d91eb64e1c94247e7a6fa02440358487011e4ddc3f392ef00d64b6402d81d525ee412c808937b1f1d4bde02d92f701da3ddc9bfc1711ecd4bde9b8843325ed4dc64319370a5ef21943f682e905d60a1c06b81ab038e478c1f981a88fcf01ac97787e6904b0ca42bb47e780d64b6402d81d50fce1a7497b80ed010e3d9c219800f10c6059c432833d104a4a0e94181faa5ef4b6497b8433010e3d9c007886302c621940d587ed2506035a3f3c7e71f1d4bde21b8095250a00cc97b8864a6ef0244259806b011e42cc9bb806b25b23e24076806b25b23e2404a869d00b6021c007816302ce06ac19e80d124be20a40fd828725914df602d81d5012212cc0358487011e4dfc9c492d91f1e1f9c9be904a8fcf1384019809501da) (ReplayFast.packedGroup 6 0x4260848095005e10e477a81069b7f00f40f642bb80760aec98a907a9b7b188c2cc42bb80764c2c8728dbd228e01ac04484b90576454a6dec03b261643943fe8ff300b2050c23785870d52167c6de80870866024400b8487020e21dc43d8899105a4a0c19e8dbf073e073c0e88323064a2b8c0cd83bb083e0a0c1714dbf8c5e0244243803b067a0e7c19485b722ae157c0a48561027244ec0cd81c1097a3eec54e80ed22a136f60bb91249a6b12e404547fd80ca1ff4859913a8ffb019404387fd21ca02442438029007a00ec866903d0cfa084c8a984b9228e158c95c84508ffb1ff489282ad25911ff63fe90cd11e7019415a47fd8452083c8a990b121c918fe01f84bf0115143e01c88ac8a134b647dd42bb8426433415ac03d010d082628485c90a1d054615d86b72369050615d88f281a3161c9a7405b88360de2000c05b000203447eb806902823f1c043803b02e23efa0a0d0c11fa601a415a40d181a2000402d80690122121c0478087005200fc01c803b1faa3d6c7df84e101f23f448ad8fdd0d42158c2268865243211c4083858523723f1a083c06123dd035639b866881a3000402d8091090e03447eb80d51f8e01842c3863f10b23f8445188770ffa22642958d351a6601a435b8209253a0cf40b88fbf00760c8c2178141033a157c09b85b7020e18bc98481508c7f000406a8fc702ee3f4a06ac00100b601a406a9179056a3f4a15cc71924f21d6c44e886a856b4bbc9b740d58002016c068809100d2130c01f852b1f1a34d469986b7040e4a7415c82b506d20d8c1e68fd302fa1e346df8fbe81a3000402d8091090e023c25c84b31fb63f5403492d90c923d6a000c05b00d20244243808f01a212e435884bf040e0a1c96c800101da4c8c97780871f163e2481f8f6700521a84861856310e621d48ca88c7264e1142000c05b01a2024425f84b9090e023c82380d500d21ac4103828725b218fc02e8dbd26723ddc239887310ea465492f80d3000249e47c981770f0a3e1a6dec05d012a00cc069932b24be161c43a84728c7f01748228fdf25ba11ca06ad047011e016c068806925b21ac41038287012212fc24391791f1a42dc947805d209a36f492681ab01aa18fc92f803310ea4a447ca4dbd9b7a3e1c0be8f669b7b017404a803301a636f492f856310ea4a4480b504d80ba3e2497190b8a08f016c0688091097e12e4857806925b23e2c04784e1012a1ac41038287090e42f48238059209942f603484b922f2428497791fe92470174239892310ea472492f92a3269542de04880d1097214aa822c587208942ce01f80869b7b02542708dbca09f104421a504b80661384802c5411112221c8ca92190e5d3e4602e90c305224b7a068c0d108de0244261805b0a8700fc985420b85e20cc206bc6bb040d034604780d100b63e4403492d90122121c9778087007e130c35e90c104164c8c9ba8ae501ae2a7c0a58543267649aa7c8c0d11f2245b27efd0451f12016498f4f9180b601a404884b301a24bbc7c890b29f9f090c3344f9180b601a49778091090e023c96c93231f222b9411785ab2706427a7c8d21d21193e3e2e785d70a591fbe1f283328fdb133c26b92ca8fcf1a1c3c8420b84162b8a06bc5ab15c9035606b800501a9034602d8069012203442198087007e130c860889506ba2b8c97940d1811e034407687e700b6023c076806925b23ddc0bb8f868fcf016c03492ef0592024424391f7207e3e2c7c78f670d2e4014320c7e710c503460688059000a190402d806922b60244243808f0fde414c825904f0d763f3c10340d1a17a42fc02d806922b614ac02d806922b60b240488487011e1af4802820725b24c2c01d937110ca21a43f687eb111603447e78f908c83016c034915b05920244243808f1fbe001402c87ef0a56412c82786bd200a081c14386410a82138496c8f768fdf016c0348091090e023c8fb9315001e00fc01d8163098606ac35e8207050e03543f79195216d3f7e85e805b00d2456c2958fdf217f4dcc8524fdf80b64c2c01d806925b21af4103809109660b24243808f0d3240143f38fdea17b016c0348091090e023c98a803f09861af41038069262a003c0b181ab050e035c3f79195007600fc8fb90b79fbe42ce91190a49fbf4dc47ef5085a44211d2841c5d50bbe14a2828c57508d9412632b86f4a07f01a48ad92d91f21401602d80690d7a02442598487011e423c1038fdf01da4b647c44fdf80d2456c85b8fcf850e190499e4ae38c5606f2320c697110e222c46188b50c8123ae85f90468c831c0c32086c28c934a140a3c4e1062d016e02d81471fa2023c47580f91eb647dc7e38fcf012219247eb86a92092121c2c3847710ee22745718fdb042a3f7a571c05b1f9e051c10c8fd091d7016c7e7808f0122051c3248fd7090e4e42324cfd1097208647ed453f8e9215da02dc091090e016c047805d0a7e051c83f8649207e161c2398875111603cc99e464981e6121c03391f70c9212fc47590888c933e0c02e9083258a00cc99681ab249a40142b19379089a192492448eb81e6017434d938f08e914fe02d805d0122121c04791ed10f620b43548ae3051a07ec079887524be035c0a4805b00ba0244243808f23da21ec41686a915c60a34079887524be034c00088eb0a7e12fc4399195028e4d4482292790f0a)))) (q (q (ReplayFast.packedGroup 6 0x9ec8dcc68b03e546d62a9859aa3371204334518983f20d328b6c06f004d45ae03a91b090a30bbc0fc885110760a728abc121032945562a98576a2a70eec13e51518dbe2d028a3c3010ead44ee89d84e683330f642f680ab024e06623ffc7ff030144ee440880aa24b1a3c0f747ff8ff61ffa887c68904f608fc37a50e58af615dc0249268a19b011c0f650598d0a07ba080c0a9019a0b3c0d881011e031fe440b405fa0b2017c03180611db5017e82c8f0100be3b8a82cc05300aa015c82c50c38d0a00f40f8503f89724cca7eec06d22d53f5608682fa82a301bc0a84f578c3e1efa13ac56726c505060378140819f033c7ab827521ca3f541088fdd008e4332418c7571062096a7eecfd504ea43940678f570422086c10f90cd224a3f748a9503d808607c27eacfd520793a4e348903e84eb033c7ab82751d26454a85fc0471fb942f61e690b98e3e0bea85bc6290f7d1d76020875ca167081c8b9929c84eb033c7ab82750462443a857c0470d1e0cbc0f9507b808a119a826c691009611b27c9c24507991b5e36b824484eb09d415786b7040e01cc7c95047883a1efa822c32703e540fe02592e4a02f46242275011895e21b27f9c67d0a113f8634184bb10d93f7e024933490db01144364fc789d6226e440889a8a471a0c7e345218a42148a7eec6851fb70c940f94fd7891e11d274ac4bb0d91134626886d88fab0bc41bc4275a2aa09d43ea9153019e3d5c74a90e5042243340238fd69fab033c0bd8f569f7749dc0fd4e95819e3d5c749ce93019e3d5c8bc817f22491f5600580cf1eae087c119823104564394892910f219a012c0238043227640f47dd84a50faa451c02b817120f60d8c1018287055a3fcc04a80e9253d1f560678f570466449410f90e5218205b483d4275a2aa09d47dd8e950fa93f4e35786c89d2b033c0428f568fab033c7ab8fd322a61f548668211044e439489291791d2705d483d47d5819e3d5c74a8e930d0a07cc7ea907b0faa439410d8fdb22491f5603987d49fb7033c7ab83251faf05ec81e4fd5819e3d5c0b9816d224a0c9481e4fd3819e3d5c03f802b1d2a3a4c10f8233046208ac8729125221e43347e9801700ee01cc037914720f63fcc0b68095218640f443983250fd207b409b8247031e02b27e9cfd3261a193c0f981f1062a097c8e383cd06ba080a7e9c269064207b27e3c4b108d13efe35e820684eb033c7ab8275219a08ac108822722a6439489291791f2741ec06781751ead3e2e31781d084eb033c7ab8f93224a09d4872821f042e3e2a7c9c0cf1eae08b41198f8ba21e454c135892284eb033c7ab8e951d2609d47c5910e84eb09d413581f124ae193c3288315261a471c00a8205048a0d741e64f8b8462454c342917903e641ec192816d207909d619082749eb700e49854ef58d1e07ca54ec06905692a6e2e2859c92471a140f841478aa64ab2067c147019d14262b18450828f051c8878509219a150e01e93148a130894106822122a643948bc912484eb09d40f640cf8a86451c03580cf0a11150e2a180cf1f7600e4237859f0122051c887892322a62a6c10c90e49537121c83d85871fe6016449191530d3611dc439919500d22a6c8a884bd2276218c977903c953741ec2c38ff3028e443c0798ae49247121c83d858708de3fcc02c8147221e13048a880f308e621d443d852b24be20b43558a9b21ca01a4237852b040e4bbc1438922953701640a3910f051a1aa48084543819e143c7dd42bb8b0e124423b40cfa0f6033c7f9854300ca0aea48cc03d04fd150e0678ff300ca027c83d85431232451c25984b72276454410484e115b1246683d80cf1fe601942a1848708de01842c3859f1536454c34d891924f611da54dc09f097e130489d91510412138456b4919828e443c1178225224a43348fc937d22ad150e2438147221e03e48a884b71f26130497791472276454c81e80610b0e00cc34d934724e1033e83d8147221e02540758091090e150c0d5891925de01640a3910f00d601a48a390e50b0e1aa414680cf08ed24667ad907a8fab1ac4342929d040e07cc8b981f08a8702442438147221e03ac04a907b00b2150c8a3859f0b0e05dc54e912502e2051481e89190faa4c4c8724919807600c401990cd22760c943fec69103e5150e04f84b3097212dc89d915322a2082421b803309c24a1448c8a9b10ca05143e842bb811200ec7ad4147a62e3bd4872933f22aa01a43fe8ff3028e451c02e90c310e621d48ca925f1f163eec04a82bb22a203b4069828723ce454c942854322750aee77a90e500d23e4c89d82bb207a3e2c7dd802f0ffa3fcc99f9155028e451c8618873232a158c938845122a619ac3588f9589821b227c9c03f097a022a7c5c7fd1fe63bd4872933f22aa051c8a390c310e6465403482bb207a00e40458f8b098212f48a9886322753e2e77a90e50ffa4cfc0a3852a9eef1a440f841479dea439499f915500d20aec81e81471f7600e404584b3097244ec8a986970c81051e0a384b70121051e15d903d0ffa3fcc8a880ed012212cc25c913b22a6051c4314ef5a62e0aec81e8ef522a63ddc033863f227600d42b18091098212e48a8914723da21cc8ca8451089a19ac33e84e1219a3eec01e8f8984d607c27bbd07b05763d6e0b8903c9deb0aec81e8213219a00f498a817120f5) (q (ReplayFast.packedGroup 6 0x4a7446091d320b2468c1cc84871a7e387c49ec4e5201523066d988bfa2f205d46c447178786176c4278b8c8e07241c0088013076a0f1c14085df0baa0ef42e683c30bb6232449e82bf0e06088c118822d11821c5c6e38e81117e38ca460c3c30bb634246918d13117f1a14358884f172d1c5e2e685df120e17542ed88c9078e0ef449e82bf0e06088c118822d1182143416180290022004c1da828101ea1c5c45f84e5273122fe1288aa48e2f1c5c7228675254e139424788b9917e472c22747178d4210e412886cd0d622bec6d98e1f0d0a19d495384e50cd222e44cd87170fa52bee35883c30bb645e44278afb0d0a2e5e3348b8da7221c9a57dc5d508de176c2d18db71b12372c272858b176123060258b8c8e070f1c1de893d057e17342ea85df0bb62324483801100260f0c38188c1088e4eb4112822119d6336c3588683109e19a43c2872691831c0c65f8251076a0f1c1408907077a24f415f93af0d9a0a1c2ef85cd0a1a337c95384e51172230c552929b27611c0e483803d1aa617342ef803f0a1a0ed41e38281077a24f415f93af030e17542ed8703275a345c11282211c8a387c42c91791caa36542ce858915f62ec40538aa88e070f1c1de893d120e00f46a985cd0bbe00fc286803b0d9a0afc1438029076a0a042ea85db1182342495384e511722a9446180f90e06023c35091bb1b7523061da85cd0786176c1128221118213946918d011a261e14696857b0672159c1848b96918319d4366818715f21b9445c88bf1182230c8e587e10e06114c0f186950d3e049c94e8d6906ca361a9d7ccf3275e00ec11282211b023a04719917902e2369a9d8c3c7077a32fc67180f92376339a9d7ccf3007a371a9d6d3ad009600fc66753ad99be00f46db53ab86c649729d3cd7102f2388a9ccce3d0a364e7a5c6c0491aba26560c5818902f205b46d98d8906c6058249ec93d132a2e349cc53a1809235729cccccf273608c410386b11b812e364ca893d2736088c11282070d6233aa4d5cd0102da341a4cac93d132a3424112820d1a46479c68549958b9a177c483803f0a1a0ed41e38281127a354c01f8995135636da4cac03f044a08344ca84e51c8a479c6eb493d8b9a177c0c6818b23a61434483803d076a0f1c140893d197e085c68582070d6208c4691493d84a224f44d5c4e5132b2e341698aa4927b337c10b8dd7040e1ac41188e44920f0ed41e382812746241c1da83c70502062c1de818d127a354c4ca82bf03b226ac01349959aa626544cf85df031617540c68d3703b2009c22085309aa7354c9cc8d269aa709341288dc49a6f34dc148828d1bd534de2ef85d50b9a176c69b828f1aa5267e0c6818901cd24f648383b5078e0a042ef818b077a17340c681891c1e343c7098daf133e094c286843f004e076415f8dcd132a0a640738d3a920f0ed41e382810bbe062c2e6818d120e383c687893d1b5e267c285850d087e009c0ec8dcd0cba19541098e951c15267e6d78253031606349d084e309ca381c6ff843f004e076432a8dcd08d212f44a7c21119ad24f66878e0f076a0f1c14085df0316061c2e6818d03ae474c013850d1bfe13944cf894f014a246a483c3b5078e0a0449e8907031606349d3825113564ea64d38026a747062c0c693a2a74f342c10682191a12248c69153a5841a023a9d1c1f103ae194c01353a1831606344ce899f004d4e7e9cf84e309be345a9cfcd1f09ca39029cdd39b041a088c669539b9b56085c6675397a72e089410c8daaa72f37041068de2927b0ed41e382810316063449e80271a4e075c6e2824d030e24ec9cb899d014e24129cbcd2703ae371412685df0b9a142c28e890501d6354249ec3b5078e0a044838de7272e08346e249078bbe062c2e6818d03b2009c21f86530a1a24f4693890703e23712483c187049a241a49ec5cd0bbe10fc286939b12794e761128d22a737093c4d5493d8ca6061c9cd8251120f267c49e80a7120d4e6e0f88d08932b062c0c689951326009a9ccc24f1a114e5e32981f08e9b180c1f8874ca72b04cc1cf5391864e07ba9c7c0ab032d4e3634486870aed4e26313877102ba16729c1c84b10bd1b563ce86d50bc14dfe0ed81d905794df62f59156a6f304d43a4857ca6eb05540ad8026a6e70904161473d8e7a1d2c334537185b201fc082536f8bd64d9a9b4c0bb035109762eb85d10b39096612e83a304b1238631188e10a614d9e1ef80a5032d4d8e267850ca6bf18143a0935387ee1eba950c60b25414d361e982cd2699432e77c90cb043e422a9a8c65f0ea10b163b486250f7d0b0616283bb05814d3e3b4846aa69b08e412d534b8c3e4d1e21091bca67b17f48cb533b8d76081299cc72b061d4cd62ad8116a6670fac8cb532d8b8e1672995c06f04054c9e86488e706ed4c7e421830ca633135c04e530d813e0952984c68b03e14a0632c9280a5ef092418552e786c601cc8d852e38e463f5296fc74306654b763149202a59701cc10152c58d1607ba95cc76b0f7d32463ca8793192121263ec884906954ade1d5830ca55b1a3c34587b2a5471b7c2f987a4a5430fdc8cb529f87560924186528b8e861eba927c1fd249d4a0e3b8859ca4ef0bc419a52718e8249a2935c68925c949a61fa85fd0f5d49264258814a46f1a3423452238d6e081290ec06f058547fe10890d4a3df) (ReplayFast.packedGroup 6 0x2be472084ab0936474c13d8b94893714646b784a50936354a6b7cce3091a337a255caf9023e062c0c684ab23a635bc6ba4e4195f2062c0c6900b2536474c255d2c3094a12ac72052c399ce127c66f529b823e08c46ba500b823e08c48058d75023d402e57c811f078e062c1de818d23a635bc66f848d19c6146c16182191f7e334a5cac68917293e4607d80f51a3d39462ef85d50a4d37be04a80eb1f212be608f818b031a2be46b78cdf23a635d61128cce9adf08c408f4d538a3238f2640c0490dfd2e5627c92b295f3047c1188af895f7062c0c3804702712be61178671197e336c01982250432333c6698af910c649e466390af19ed2be64278cfb0d324e1a08fc11f076a061c1de8189086a071a08fc11f1c16062c0c48af902c605841b183671b9a2e542ed85d50b3211040c5818d004e075c6404af9831606346c78afb15f210fc6a9802703b2373257ccaf9104b062c0c385cd0bb604e441281369aa7047c705818b031a474c640c2131b5d2e5e344816a972b084c10f8daf007a335a57dcd8f15ee00ec57cc1711ac92bde6c7817519ad2a9e119822b1bf23f6c6d7416b89f211a208fcd0f0bbe062c2e6818d023e05ac013843f1bfe2a9c703850709c2381c2ea85cd0c7a18dc51e4aa7831a062c08f816b004e20ac056867f0d92130466b899b02fe37e2528c54b0399266e2208e03087e37fc2ea85cd0bb61e143c18e170aee386c2cc85610b0a2942483c7410f5d05ae08f890719ae05ac69a8e0282d7047c41580ad0cfe05ac24386c882d7241c66b8d0f03ae36bc01881d91b9a047c056867f02d621941078df9133637fc93c87851c2d266e2e685db097e1e1497292e90af505ae0ec8dcd00c61aa40eb8daf0316062490c8107252211dc6c78e1b0b0605ac1b3820f1bf1241e0eb8daf03b208446e6482b83160634961411f823e20ac66b48c18a960722415c187031205ec0bf81751aca37e46c791b10736071a381c5470d91047e38180ad1bfe00f46d7867d007635941da83c704f6343c0c385cd0bb6158c2bc882b1c0e485c270811f1652029456a482b8cfe17542ed84c10d921abc3568e031c36166424585851901207635886c888a720ac43c8478815b241c05684531bfe1c0e0248d65007e05ec66b4453815a343c707890708a6094c6d7803d008e335c0bd8d6488a717342ef84470a1a02b46878e0f09ca241c1da83c70502114c01e804719ae359438181791bf11c0e3818d65064e266c5ca47039aca111c2e685db1c2e15fc57d44538b9a177c223850d015a343c70784e50cea241c1da83c7050236bc08f8cd7009a114c66b8daf044e37e2229c1890422373497381751b1d047e6d7818715f200a401d8d650242061c0f188212396047c22940ad920e0ed41e382810bbe17340568d270e061434724881d19de00f46a98dc511822a9c5528e6f0982089473e4aa581f213845524aa79cc2061c245893d95462bdc0538ba8918302b4483881d19de00f46e282251cfa207e25c8090903b02b41da83c7050220741188e7c903b088c6e28685042e08b40f78de71c5e1ac41cc929c8e07012c01f8dc5044633ba056c907076a0f1c14085df0b9a1c0c4608def04a224f401f850d015a20749d6881f1c824e7c805481f89820894722481d84a213945da40ad8bb6173401f803b0af2177c2868def04a202b42728ba9175e20749da849d1ae214646ba481d830e047e0918af8815b176c2e6803f007615e41288029275a35bc056939f175216cc5d740ad8cee074c12885191c7a089472280ad03c608841848e1f0f0a3942056c439103a207c3f5851d1a820254075805d015a2a9c08f87d0927b0ed41e38281120e1c0c4608def04a224f494d84e5275a337c02493af09b617342ed91cd172e15ea94dc8c10e06241c1da83c7050237bc9d9893d0a32338c1288029276a4eb466f8049198e4a6c40f87eb2732025407580b0a76b177c2e68447091614345d4493d920e1c0c46083b5078e0a046f793b30bbe17349da844709ca143449e53b5a75a337c25d93af844a33aa49ec487120e1c0c46083b5078e0a046f793b304a2147466180eb127a4eba9d9c251076a0f1c14085df0baa17342858ce709c618f431b8bb2a75f061c57c8cdf0092331c22e8123175d4e6628e8cc2a53719dc12881e3044208941848cdb19d61e1467b500b81f22a9272cc03f007a00ec72c818715f204840918b950e922eba72cc18715f20ed42e683c30bb60ce42bf8b95024e2eba6f7c5df0b9a32fc01f803d007614346a98d09044a348c6f7939f1a02345c2e685db0af2158c5d74def9a02345c2e685db0982146468d85790916158c64148c191821c0c1188d230d56348c1da83c70502085c111822d1a163424689929d0d0a0e640f748c18e06241c4608def1cb2402c118851d1a99402e118900b1c8a012c902c2231b81402e07a848f1279396628c82311cb937be2ef85cd0a16230412883b5078e0a045da84e3046239aa460c223118134b624c84a91cb12e5e26d91cd076a17541de87850efe481421a87bf17822e9c5c6c7c71785266e0c3812115f12306460807b2736094448383b5078e0a042ef818b0b9a176c0c691d3008e1a14286822d13364e442bf82171bae35846f784e515f7159c5d7499b842e374a460c22d0e061aac07a83b5078e0a040c5818d0282))) (q (ReplayFast.packedGroup 6 0x14a410b81411bbd0016056811f0936123c0bc84ab0bbe0f1c0c583b50baa063400284db00a6149c294886704f6474c0a0805509c2085c6eb4055842e088c1168d0b1a12344c85f91791355014e00284db023e126c2478179095602b42ef83c703160ed42ea818d197e138466f91d304f60152002c0ad023e126c24781790956177c0c585cd031a014c65f8ce301f2028466791d30a0e337c7288867048e122401985412096222400287e9016102860298179091e177c2ea8527076a0f1c0ef827b197e047c12680ad0936123c0bc84ab0cfe062c0c686ab10ce485c21f86c908b24ea2029c48f02f234b408f848f093605e4255818b031a014c10b82231a1634248e9872e80a7047c1118053023e123c24d81790956177c1e3818b076a17542e685db031a028413d8dbb27362e540ec9179109e36242d18dcb0b16268c5d88995004e4e8490b40a1823e123c24d81790956028410b822d08ea376a050c48f023e3e449b280a0918339344608d408143123c08f8f91093605e4255822d014123060a08dd6814300ac05090bf00ae06340c591d3042e23048bc884f144e36544518e54944f015c802472f898a468a050c057031a062c8e9802b1c3e0284444854081434654397405590ce149a029c11f049a091c247849b02f212ac050805700aa014c6ed8db91b324e8c8bc8047274d028608f824d091e126c0bc84ab042e08b40508ddb1b7211d67119179217e36640b68d708143047c1168217049a123c7c8849b02f212ac056818b031a10e42a08887243211d434a86a1014210fc8e98dab1b8e2b9c6d940a1823e0934123849b091e05e425580ad0bbe173428388671c9a02846e38e33217e3602050c02b030e028459647d1a2f2369a050c0a10246046c2268865147e1f42255c5df031617340c681891a4633ac7358e5d092a12ac56b824d1b82075c8e98507098e289c01380471af2085c116816d1bc63a047154ad79a4633ac7358e5d095612542ef818b030e17340c682231b82075c8e98507098e2c8c5d48a27004e011c0f28d7902423022255c18b031a13846b78e4482f3047c24d8ad719d606340c584410956076401382231b82011c6bc817902da367a0bcc18d031611040ec8027044637040238d79218205e256bc4ab091e02b456b8d2b8cfe110436792270d7a177c2e683c30bb6225495e87650a0e1c9c39b86f495cf07647434ad7895611bc247811f0bbe17541de85cd0bb6390428391a121823efc42787c30b3a2b5c7c88d2b1ce6366c5738e789a5717542ed859d077a1f0c6958e4d1caa2b9c6ca4d2b8baa176c2ce83bd0baa1f0c69581751b5134ae56c84e11a56341c573c5890f6e2b9a56bc5d50bb616742ef85cd0a0e32fc6738cdf19964ec467d84e10b122b5a959c63d2537061c0c481caa343123c2ea8189076a061c1de85cd0c7a10d40e64e4189561af495e44ab9c82334c2478ce7197e12ac35780ad0882047c2ef83c703160ef42e685db031a08549cd8cdb03ae474c85f850719be331c2bc84e10ac63a1c15f8cf3051e2f8a743c67f0786176c36786690f0a1e0c3934e418956047c10b822d2736374c85f88c182f6358238bc7370f5d12ae24d88c082f305e4715448f823e126c38b8ceb091e0f1c25583bd0a360b0c10b8fbf1bc5123e24d871719d6047c69184ab078e062c1de818d1cba390415f8d6f1cba33ac07a8e45091e1324743500b845a38aa743c18b031a062448b8223045a370471580471af205b4740d3ab1b3d390624d871719d612ac7408d23023e06340c48e411c8a123c6f780e71a99390608f818b031a35be8e99204918333ac6b7811e8e2f1c5c25585df0baa2304357853091831c5c25580ad0cfe390425a86c88e2f06341da83c70e2e09ec2558187077a062407382bf1182468a38bc717030e06242a481c89c83177c2ea853094a30b345554717815a0ed42e686fb0f5e0ed40c383bd03121c5c3c2843514a12e56111822d1b651c5e056867f0df2195c364470387320cd2255c0ad09561c5c33f870325652cc624c84a31c791c5e05684ab0936047c67586cf042e088c1168de31b8238ac0ec86b70d164e8c38b8a0b802619a2255c0ad0936047c1e383b504f61a2c2558a0b1662348c5ca86b71adf085c6f14b958a32397402b80f5172a3a1c35282171bc605041038d4d050e354e04a92e0972b085c1168de3109e38aa598c6ab015a1b3c1da83c704f61a2c0eb85d5077a173459887bf172a468c2a386f50f5e1cdc3a186691833004c0f94b95878e0ef438a851d05792cc635580ad0d9e0ed41e3827b0d1606340c591d30bbe061c1de85cd03121e0c3bf84350f5e1bd436491a103991c0e35587029417047c24d80ad0d9e0ed41e3827b0d1606340c591d303ae17342ed8cdf19d61aac28c8a0b004e19a402381e5198e15e42b18c1919a62e5467181870baa176c5984c1999c6061c2ea85db253a1d94598ccfb0b32161460c81211661282e28c86ab031a062c8e98cdf0d160ed41de85cd0bb6004c6a98cd3253a07cc1cc8cdb1ade1dfc21a857719ee109c2b08a0a9adf062c2ea83bd0786176c0c4859902c60de26a9cce30baa176c5ca8cfb0b3216145334b958f062be610a8cda895706340c591d3090e146425588a719d512ae24384ab091e229c72e44ab890e229c722449b815a0f1c0c583b5031a) (q (ReplayFast.packedGroup 6 0x2a96039836304052a8e06585330bbe175415785450a5128fe82281f3144f0c942bd49a39bce086c41e82111c5e371485f899582f635f2460c619036120f66f3821f1cf9207e0c6818900ca039a3ebc5df0baa151429346499c26085c6f5454580ee3efa255c85d0851126e249928c891f061c0c481c6891312246e682311bc5122610b821f1c1505e60358528823f0e7421a411b845a374a004c0050016335c0048cc300de05e41da83c7023e05e40028009198601c4037806d19a6335c1e383bd042a336c23c8cf3057e0a3c3c1811a88f3006400d86ab1d0d0b7e33f88a682f300140048cc300de334c0bc8cd68237332c6698ce30baa0ef41e185db19f60dfc2d1858b06922f3a004ccd7000a0024671807719a6046c0bcc21919d5046e66b80050012338c03b8075078e0b7c665800b076a046c0bc827a85bf2be46694179a17e05160b88cc6823f0a0408dc923273500be0c3818903910026002800919a601cc66585870baa176c237859b197e335c05183c7076a00bc143829119e6046c1408cef04a22aa208dc00519ae1adc367871500e6332c00d83c30bb6488c0b88cc701a633ac1128ccf0d1642bc91387730e4d034e36786b7077a0f0c33f8ae7244e1d941bc402f800a002466980731996161c2ea85db08de166c65f80950146013c01781fd0402046c069925f10ea11e4239869b090e4ca4675411b8b0e32fc66b83c7076a06241408cef04a22e740a48b44805f00140398ccb0b0e17542ed846f0b36028c5584009887232fc04a80cb19ae028c002804f00160f1c0c383bd0b9a176c0ea81f7051a0af49cd8219042a33ac66d8685217e07cc6638327005e33dc2bd85651602046c00440a38146047c0a280eb01de32fa0a2c11f000a051465f8cff00da05d46834145823e028c002804f076a061c1de818901ea330c038806f00da338c6698ccb0d52071c21a858702f221ec41682d3028a07ec1a48cfa82f3334c3548478828b047c66980a304321e0c675411f81460014033806b00ca051408f8d1b01d635120a2cd0701d634c208fc1870312071c1de83b50b0e10d400285d5030e06240e480690016173431e8145023e05ae0b88d60823f001400581870312071c0e485cd0baa18f40a280a300ca019c2ed806b0b360ef41e38069057a047c0b88d2e828b209425e8090823f062c0c3818901d60a345a48171029234045e78397026d028e002804f078e0ed40c385d5077a176c0c48d0f023e34ec07480ed19ae381c033806900d6363c6e682bd1c06166c0ea86a90b0e07240518aef014a029c5a28b73050213e48e040a3887202540668479160621cc0a280a30fad047e032806d15ed01563298655004d014e344803f097a05aa002c00500a6061c0c481c90a960242029c0ad00aa014c16f811f093639aa08fc00500aa0b7c02986b7023e02b494e81790d1600f40f9822f0732389a0bcc2df02f2047a16fc00500aa07644d584ab0c920b7c249849f1c790b7e32484ab00aa014c35b8207050e047c24780f90e0200140ec89ab03ee0b7c71e88c10d3601746a942df831a062c02a81d90912009c3298649023e12ac02986b7040e0a1c94e8141091e03e400283b5030e17541de85db031213849428869044a20f444585450c5e072c212843505be213c8db8397048e168c0fa80008913047c25580ad00aa00140ec89ab00a6126c24780f90911192608f84ab015a015400281d91356014c24d848f01f2062c0c68441004e00f440f84898c9200f4244481f893e1222255c0ad00aa177c2e6800503b226ac28380530936050408f848f078e062c1da818d1c8a13848418441004e00f401d827b1b8235e41268e58893705042ef85d50935123e02a8053015a177c2ea8141091e348c24dcd2b0a51123e08f805500a6050400281d90bbe062c2ea818d091e00f401384410a51123e1128d0880a7123c002805503b2047c0c5818d00a639ac7288441004e00f40bcc225011d014e002805503b2177c0c585d5031a014c01e817880a7047c0028055091e014c2ef85cd03b226ac28383c7076a09ec24d8aa5091339141128db682f3009c220852680a7091c050848903b226ac0bc8053093e348c1268dc080a707644d581790316063402989950882009c014849b01f209342708dc1062e484a24dd39d1a11123e2ef80050baa207c29344899a3e09340474179891e345a02ac49b09560ed41e3848904f6015408f81791a36265407c8aaa932b177c2ea85cd0bb6346c1268dba89370ed41e3848904f6001408f80ad093634dc4ca89a3044a35341468de2934736ac1468d32932b1b3c2ef83b50baa173433f8867242e1bdc29489070b41126e08f849b077a0f1c15e84ab076a122413d8005015a061c2e689a30caa198c4c9893f049a02ac6dc89b7242e26542d049a3800a268c4d5c18b031a10fc01f80269347047c1e383b5091209ec05685df0baa1734283939710ce14b224dc4890936047a4cac9070ded12ae2378489023e394425593968e5f2b1c54980ab154512ae05686cf076a0f1c244827b000a173433f8867242e1bdc01f84bf120e49aa24dcd0b041a3422247c24d1b6d122615a800488eb075c01e802682f30f1c1de818d0312039c29282be814300f49d140559bbe001415a93a5023d014e2378e50800b123c0028ce702f2047c2ef85d50a4e) (ReplayFast.packedGroup 6 0x33bc8fc8e2f10f605f46be487b8316061c19781368c7f075c0c5818d0c7e3984220802700ea20f60ba8da2905b01bc156899e90571a3c822463f815a01ec360811d08de132208ec7d71cde02b425e8cef132a04746e2804b0fae39bc05684bd19de062c0c3817f026e0c94717411d8fae39bc05684bd19de12ec55840ad815a18fc08e8d5100e20194416411d8c7e02b408e8da300ce01d4416411d905621ec0a180ad019601ec03c811d1c9220f4467c6af257921ee31f80ad00ee01a4416ce61093233ba31fc82b023a392405687d71cde17541de83c30bb618fc73e8fe10d062b3c69380e91d2a354435886af0d5a01b46f38e61019e0dfc2d18da30b160d2461d463f823a3924056800b0b9a176c11582331b8a38bc34881f3208a289c972411d815a18fc707811d00d201cc6778da30462088c1168e7d1b8a2bbc717411d8c7e04747078ad71bcd04766f3863f1c1e047405683c70baa0ef42ed806500d6019c6a882bd1cc2368c2cd828d0b0e2f7a31fc189023a02b402785d50bb618fc677806500d201ac0338d511bce39846d1859b0d52161c0838acb16da21ec066882d119d18fe563847582fe38ba08ec11d094633ba08ec0ad00d6122c73040ad8c7e39f45548e49094226ac693863f1cfa02b45548e4908ea245c6a880950ce200cc21b85cd0bbe14341e383b5030e2bdc67780e90e5e2a4c4898283008e07946be8ab9024e0474228805126392bde23a8aa91c9217342ef89ab0a1a349c1e383b5030e176c01d803d0af235f41418563164a31e40558baa922f06340c480e7055a379c10f821319de00f46e24475935602b431f8e7d031a062423a80e7055a379c10f8b0088eb2aa472489ab1a4e18fc73e87d71cde0f1c0c583b5031a354448b848d094a398467784410a32009c23a828315ed245e4d58d270316063448b80e9160302246774af79aa207646f383c7030e0ef474582c70532242449f80a513252aa631f8e7d031a062c8e98dc5087e2aa401381d90426379a554c18d0316474c6e2863f1cfa00fc1158cee935718fc73e8af70c7e39f44d58e610882062c0c68a23004e379c0eb82131b8926ae31f8e7d030e06345548b01017e09ac6e2822b13552c0601c804115f326546774af78072010c677822b1b892aa631f8e7d0fae39bc55184fb1c9212343eb8e6f154613ec72484db0c7e39f44d586710d3600b44d1844e95470f1c1da8187031a0304062804304f9268e02b886524323f5a31fc63f134626ae96a8cee934718fc4d18de7042e08447078dc5008609ac9d149a38fae39bc31f8fe11c920ed42e683c30bb61ac44d184411446010c02086c91b8a35f43408e8f067215fc18485671816020c55d49a38d624a7431f881f1c1e088c1168dc51c5e010c342839903e518fe31f8e610fae39bc28d8d511a4e024467780e90d5e177c1e383b50b9a4af4364850d1c921a14141818709461cba31fc0ad08de207c6f389a323da21cc8ca89ab19de022c31f92ef005200f47248d7d1fe637124d5c18b031a086c1088e2f1b8a1e148e98e8f254a39224d1c49910570244677481f8bbe1754858928f0a611f5e2ef85d50a6620ac29489a30fae349c022881f0966498240fccef103e26aa511c18b031a076403b8026935720ac2ea85df0a6614a240fc82b103e371429985df0baa088c1088e0f1bce01dc4d549a38a6617342ef85051056207c6e287d71a4e0f1c1da85d5134648e413e800b007233bc1088de71357456c296482b903e37143eb8d270a66177c2e6818d03122aa470789ab00e220ac0738505055a48e46f38039154526ae5548e0f103e37142998a2300ca33bc03789aa9447177c2ea818d0312039c159852690571f5c69380451552383c40f8dc5031a062403880e710560ab46f392bd14452aa640f87d71a4e14cc1e383b5059209f44d1c5df030e17340c680c5017e0114282481f8fae349c29985df031617340c68043103e2aa429985df0baa14a43eb8d270086061c0c689a31c1e09ac05f49a380ca33bc4d182171bcd2b5e10b8cee955301ac67789a31bce1f5c693853315ae09ac10b8e0e934714cc2ef85d5134601bc5544aefa17e05b46be4ad78086177c0c385cd031a031c7bb850493471f5c693818d008614cc2e685df0316207e8e9850524711f5e299809f1346354440f8de700de1f5c056481f903e33bc10d82171c5e383c563c433091d2ac61158e7c8faf0ab4037915b0fad2a8e1088cee935708446f3481f9346354429985df0b9a027c28585d500ca207c05682b3055a379c29384411356392427084751b8a084c73e849d1a6a26ac72485cd0bb600ec6be8aa30af24d12551c4b91447084c73e44758316063423a49a3934633bc06585330bbe173404f850b078e062c1da85d5031a14a4296844100d626ac72484e11562288c5518027007a0a0a558c5330bbe173404f850b134633bc2ea80cb0a5226ac72484e101da121c25c900d1cf92a8e29985df0b9a027c28589a319de1754065852913563924270806b088214b4076818b076a061c1e185db031a288c013803b007a35f46e28aa31cfa229c3408e8f067215fc184856718292a8e24f872e9447195451188a7093e39f24d5c06b007e26ac259865508d1268e06585330bbe027c2ea89a315460014554c0770a512a8e4d180cb0a66177c2ea8aa30a59))))) (q (q (q (ReplayFast.packedGroup 6 0x22a0c6c04f01a61ac40c68cd7199e088466d9179009e088466d8ccb0baa176c3c287830b3a33dc67d804f0b1217542e693290c7e07bc673463f890e12d425d8ce319be018445180370fb5063602780d3031a36bc45f8b9483df18f431b8cb0831b089c1118df90c7e06341e383bd26224874427418d877a175431f91bd1c2645e46c781d30d62076433f83c30bb6386c0c687850d3e1edc70185a31c2e1c9c21c858b0e3219ec0f7463f8d6207644cd8e8683df236453886cb0cd106361de85d50f0a386c8bc8d8f0d620f1c2e685db08de110403b854514462b9c00282c30b3a46ec02280412356289c2c486370c7a15dc65240d3a73637344a78dae80b302b40c6805901a6013c563887a81a7016433f811d04da011c0f780d3107a0e7417540d38cfe09b40f780d30cae1d0c37b40d38cfe09b40f7811d0fae010c99487430df6151c90b40598c7e034c02c87051b8e089c0ba87d11c65034e358915b055e006c03980d304091c1633f86b1023a09b400581ef251e4a741cc817f1c6518fe2ea8701014220b42ef863f0cf312d4296463f905a177c2ea87010a6105160ba8d9080b319fc02783c30bb605140ec882d01421ac466184870c7e1e0c8bc878519f6332c39380590cf20cf444a929d040a338c00d8479050e1a94451866919e621d436587b7118e1c1233cc04f0c7e1e0c67d81450f0a33dc38c85d522f2332c2ed859d0142121c416867900ee11e46718cf30f6e1d7a31fc1450142013c41685db0c7e332c0398f8d24b219e6947881f0bbe17548ee852c8c7f013c0bb8cda828b013c31f8ccb028a013c31f8ccb19a617541de83c30bb6209443d87830b3a0dfc67d83490b12311a31fc04f19a619e431f887b104b011c08e463f809e062c0c48783217e33ec66786a7132a0cf44cf8cdf104a18fc01b800b02c6160c3c282b919ed267e0c5818700920e6409b49958baa176c0c491b102ca01d42cc4679809e0ed42e683c30bb6331c33c87d710f6333c3c2833919ee15ec2b2830918391f5e025811c8cf3013c6638cdf0cf21e140be8cda8cf318fc0278cc70ac600d421b8cd303aa19fc67b867924f2219443588d3107a1e0c67d86a70e324be439687d306121e7c36587d7199d20f602783b5078621ec19a826d20b118fe027848709160424671418d815a2b1c0c6447584e613f4062418d809e18fc23a818d107911d666d847519d518fe027863f03be0474023800b22b626549d68cc719e633ac33888630d2e12849c34995932a05fc7154995846605ec6b4463f8c7e33ac669821d19b5244e6a682331a7d21ee43d8ccf19a6083c66d47dd8fba4be23ebc26d0ded18fe31f87d690f721ec113821b1b5521ee6e982111b6520f6715822b1b650636119818c8faf38ac10f8dd28c7f08cc10d8de288eb08a41198cce831b33ac1138dc081431ac4994408b8d1609dc0f8404f8142022c033804f0316061c2ea85cd031247dc002816308ea072431e863f1f1a244a045c04f011600ec3eb808b0122061c0c5803b026e04e42e685db097e14fa050c1870baa17340c489950121022e41e887b009e062c2ea85db031a245c04584c1097e12e42cd899f03b201a401389d3155201a42ed85cd0af2013c6ac8d950ac626ac6c78005044202846c449ab876a0f0c4d549d380d2176c2e68579009e0ed41e18d711c7a158c55889ab88ea26ac198830313a52ac62ef85d50b9a176c7018005044202846dd4aa9831a062c03481d9004e161c5334a279aca158c6ff49ab88ea42c4000499f82ee267a045c87b0cfe177c2ea808b00ca01ac4538530933f362c10a820f1b1e11d46c4487b809e267c43d8916933f19fc0c385d50b9a062435886c9132b130431e81c890f700f443d81771b1121ee107816b1b1520f6027887b1079244e4898e2b1b82083c6f14913922608a410e8daa922736cc1098dd290f721ec48989179b2205c46b44913807a08a40be8d5c90f7367c6bc816f1c5520f602787d7907a38ac3eb84751b82083c9858de28faf013c71587d71c1608546f1483d809e20f43eb887b1b9a08746fc487b845e08646e947d780d21f5a41ec04f08ea20f411482132616374a41ecdb3043a4c2c6d5404f8bbe17540278ac7107a0194034806b00ce362c6c782191b3e11e4298483d958e1f5e96c8004814309dc050463f8baa176c04884b70b3111d601e811c82f319fc37c41098cfe3f4a027c04f0072002c2478433000901560c5818d00a9013e02780870bbe17540328178809f014c0488087090e130425b804f00ca01a4412816b08ea1a2c08e81f104ee04240b88d788213075434e82191a76343c70181091ac911d60b88d790426357208ec26d261102b60c487d71cde02b4243811d1c9211d46e280370cfa18fc67784c1096e39f4730869b042608a46f38e2f107a368c0838873232a14246be803b104920f69d593148c7f20f4056807b0c7e047426484751b8a08441138de722f238ba31fc4751b8a02b43eb8e6f096a2ac223ac475007a33bc023899488eb02b43eb8e6f0c7e39f42608cef10f642fc23a487b815a18fc73e87d71cde130457c463f823a17342ed887b0aee2bec3eb8e6f015a18fc677887b023a392425b8e610d3619c40eb848703160ed41e1818d031235f401a850910ca48640838da300ce009c32981f3066a0e640b0487b8c7e) (ReplayFast.packedGroup 6 0x1cc1034e17a3221b92709c14306a1383e8b381ac9c170cdc667857c9c0f0fbc9224e0387da0f0418d827a9aa303345c04ac79bf248046a88ac69bbf036c01348cba47a232c037875c9b470b545fa4ac78ae2368c06483d717ea2e0462582d5019a377c3a987691962185c0a78ac70361377e2b880c917021eec30681b11022216c6f384289aa335c46128d51240105460a888cb00e606f26a8cddf0ca6195432887471aa137fe5fa8c4b03f20e248674ddf839e108c5588ddf0d661c1c6f14df9a34a48026f9c3c107660cca06cc0d9004d37be17a87268fbb1f7413a4deb86660cd402381f09bcf0e2c6254de394e629dc3344ddf85ea1cec8f84ddb88421f0c6ebc23b01ca2c0c7c682c69ba7135436c4dcd85e6009a6e5c7470f11371e1f6917123020bd43344dc5819603f23bbc60903511dce3bb87729b8309040134d71a40235c46124dbb8bae149a6dcc2bf1b4e0b0a6dbd1811f9e0f326d9c2d505b62e3a6d4c0431245368e1ff8da29b4f01bc94e4da387fa2f426cfc2f50799366e06681b099272ccc41e8c929a5734ac19c4d99879a460411f86689b2b459c2144d8f808a11b26c5c01d02cd35c66b88c708e431c843344d818196050c5714d7d8c521eea6bcc0650eb935d603482029ae30b741cc83d70702312c1fe842910b6204441c884713a646945fa49d393a607e45c08ab101921d4c380834d07560a726b7c09b0489359616d8bba9a6b180469a4315862a0f323e1c62d08461f0a6aec1330351354e38786688ee71dcc3344d1b8dbe346a268c23f09a135463c8878b0d8e20b26a6c617036135262a392989a8b0fcc05e828093a703344e94d4188360f3269fc395085134ee0218f889a6f053c30b81ae9a6b0744699c3ed026602f40d44d318bee4d9a22bc4570d2534be22a857c9a5b19a469181ff06ed34ae1e082829a4f09fc141823b05d1348e3b2876f0cd1347e1c58d0a9a3702a412d405b85e2016a68bc6230a59344e05493709a1f11ec2cf4d0b85ba10a2080c40b02011f6e25687da9a131304937449b81e6126a683c3d9253d1c0e3a4870295f7181457d4af7899e2bda680c69726f5294616a8a5099ff015c7eb4cf787b6455a3f6c0410fd933ce3418e948577018415d450980da431201ac0350a1133be1ef8bce96e718745b949958c3a2652554c3f115512a461f18a9094e318a45384a278bf6289a3e8c06b0fa1339e347939099b7128c9524275806a09d2669c3e12545228e03088a2960718ac581481f863e207a3afc68d0ebd333e0258f7699970fac99e4cc78c164d4a65fc4bf26b1239e03b88e6994b105c90191930f7d31260d48fdf26c5305695b8254979f17d49c74bb18bea4c1c9c74ba9a1264b0413d4b9d826206a2381c2f102661c0a5cbc5ef02460f8c0ca4b958c3e411a5b9c4cf0a9214b25a2c3d305b610a258dc5f126cd20f62fa883c9607107c07281bc960305d48314afb82662be63a4857a95ef4cdc2834aef82ba4d6a573c1b11e02040a56bc52d0b9218f2565c617029606ba563c81110b62054425838b05aa46142144ab18c5a108c3df4aa98e861eb2553c2bf0586025c8b64a918bee065a538c70d0ece1eea513c4cf0a92142a511cb1b014e31524e9c149035926ae30f899f8ed21eea4cdc06f247d26562fd85490c79253e2a485fb265d231e37991e8917f1c1c33448758c5e073a41ec0a7032d20b63b39294904b2f8462d82d5159d1d76211933086a70eac1fe8429067f0cfc14d435186a60e9c1a841a58082069495a875c903f043485c47db8ce24e1c95247d1896e4b523afc04920a114be81f862309721a0c2d093590c02154c2974705806e19f422846498c02133c0a3463f80ce47522eacfd11fc6084475a458b8a8e4952244c4b5021111e6032852882db03ec0b641ef803648ba0c6c4bb172d05ce0928123152105b60778d48828b19c4227411b895e2e5a03cc4af00b313e48494009815a016403c800909120514045800500ee01e4004814501160014244806f023505160a28e0b045636ba0a2c2312409046e00485df0baa046c298400980f2013c0048cd719d6022c6ba411b80f2122435b811b236e051411882231b3e3704345808b000a002c0f9832502da35e20a2c0791b1e382c1158daf0d16022c002800b154e05b46b2411b823608cc1188df88237402c7054079831a022c027800900f2046c0a2822d02e6363a03cc783023606340458005001619fc0f9804f001201e470d822d042e38e46f984790d620e6431f411b809e06340458009000a01cc08d8479000a01d42ef85d500da14c20b5c39902c901e6027818d0116002400280791b1e341c11682171b22362c23c807700de369c6cc8d31093237ba03cc5cd0bb60634027808b001201e4358811b217e19fc002800b03e60c9c2bd83c3077a0dfc2ea86af0b460ed40c487af02d649ac5988b5682d71aac35786570cfe061c0c486f51ca215340e44079831a022c002800b0cfe07cc02780090baa0ef42ed859d03de42fc23c87bf26520e641ce863f0c921edc03c807102d6085c1a48e030b16312203cc0050baa173403c84b5256518fe1e383bd00de0b0c10241ef8cfe06340458005001607cc00d804f0012075c1e383bd0786176c1bc811b00de081416186cf0cd21cec393411b83de046c6e641ef842e086c6fc408b8086)) (q (ReplayFast.packedGroup 6 0x1dca3a5c3ed0e961bbc3d64d3387da1d0c554826d06652df610292231aea1ac478c90ed046644325adc0a7032519e61698bf483ef19e42984029805207dc209930296970f8c41e49d3845a08c410b90dc83ef00a40fb84170846073a470c3e322dd07de9008029085600a42088d33214607dc4e9820524464cec99582031aea1ac40398411082a23845e88b5b019a37ca470cb4b1be603344708b8316fa38ce03f837296974acc5a54df385a64a526e9c5590ec61cec6f74d799ba619a25b3c07f16cd34ce0148411082a312c4e98d3317022fd40fc80cd05a63f8a699c0290822312c4e980cb17ea07e48c849d3885a00a21b9c755029a3bb2014c029234a0dcc9004821902206b21b9c39d00520b847f541e585e20dd2014c1e500520e746994029805220840e7402993a620845ec81e506e6091c17e8399186e01fc33e8b671c6600a26abc0671af120861ce81e48cfb01fc6f98b66806b2044888402985a607e45b3907f25de02440439019090e00a401f90d10cfa078c41091cb00692d9e16981f91df9081e78d87a11e2d07961b989d32586355c0f28b67039e48741788a111426081c35d920506f12d9e5ec82d3040a080c99586b100e63fb40668ae316cd355e4e992c31aae30dc0e782f106ea284450992389aaf274c9618bd906e607e41698d56a593377c57152c386e63fae1f684349ebb3ad47ae80f71fd54af69528cdd045e33b295bc5c5256b172429852b380fe0e340a48ede9fdb3ad47f68fe6a54b33646fe82331c194876037921ca5473ad475180ed1e254a7e267853083cb01a40f252959d6a38e47f6c2331fd94036806806702c1485e77e8fe301d23e5a909cdfd1b9e086c66c51e7a41a490c1404fe588f639be31185269be7019c8ab4dbb83f2355e1c690ce83cb0fb497792d9010e079419883c104f534ce1cc820300e64cac57181ce9987188c6dd4373a5920dca489c6051a650dce65c8e6f03b23f941788df306e60de435d8207003601bc034891305e20fb4661877f1cd600245fa8b810f4203346ab491385e20fb4489921699870bc4909491397ea2e04066891319850dce7f28e6f00e60dcc8f3878ea51b0f342ee809c9be73f9473782e9037e4a340c482f107da0de435d8207002e002c03781bd0ba60f3412f8df3251f0cc43a48138a51b3f94737815902ba0dcc8f387890e9249e665885a719513f967378d75265649e45fa8b81019a3f9293cd22f1cdd3f96625807f071a3ada737ce6f1fca0bc41bb87650ede0bc46cd83ed0392061c7358de2a48b0194043800d01cd3f967378c4b17ea436c0fc8b81019a491446e8fe4a4df15742f0525f8e024b7245fc62914e222fc8de4e6f831239bc178837707da39ac6cd876f0eca378a737ce6f17e91ffe1f187ff22dd39be7378c4a86370c6c1e64e6f9cde436a92ac8471009436e03f91ec9cdf312c0fc8e6f00ce4c5497781e5007e0cdc3a4838d2036436c2b18ca89fcb0e347f24e6f83f239bc922c38d20ae3f9403292ef02e2406a91cc159240b054c90281d0a45f080c995921d80e62b8a90bce6b2427366c691520583120fb48f89231004e0f3405a85dd036602728f8c3ed03ca04bc19851ed83f20e3477f51d3a4022ac43b588caa3270bc48c951ab80ce059a8d0ce8f236e369c3ae51938ed60dda8c8c2d3071a38e28c2d22326761ef2659cc4d071a3a0455888cb1dfe1da4659814d050a415a7dfc0150181274e21289d3197137e62108fbe9b471dac55849d39bf2274a620c8ad03792f9e5f381f91881274e17e8ac71b460f5c174809124022fd403f839507fe3c34214839910b6312c4088839108e274a709d25d26290a7620d837502ba169c659429ba30a0eac14d829d01961edc70981bca30b0d2c1a681430f6e06f406582a2a2db1dc40ae8378a2cf05241a74d5d8c0a35728abc06515c5411e9119046a2231864904504ba622412a862c0bd0c124a62841d1c90b35414699d904ba146080c039859ea08f428c995852a9faf0bc46cd91730f363f5a805c1192015411614d83ab06954036179810b06613a067408c4ca017027c0c85005a60e06427f9d2ab177d3f5e178917308321e7469643a3874610a2717ce2f04a93f3e359877c9f7f1c3c3848dc69f231d0c6634c9f813e02a40d48609193d3e26267850d1a923a4a121c2431ba536ee6dd859a9eef11ec2624e95a2ea47ea747c4210e1e0afc35d87c296372eec58d8ca89927181c3018c929197108c316922311961f0a745c3bb0505324e1ea8c93107a2c6c5d94e8787aa20f2740c1f917ed39f623d852a9cf313948884ddb8e26376a739c3b9066139be0658ae29cd71e7411f83cc9b370fb40f3874706652efe30c8d9a967f2efc6988b3e9cab1dac85b4dff87de1e4c41987d91a360bb472a8c9c82a3108c3168da3019205446ff4e61977634c459d4d519aa22fd23bbc0bd0eed2bc657880cd160939660f38747066d3956198860903be4c340d447e38fc6205a3f2c7e5106d39465c78d311609389e7138b9e9bbf03846ef4e0f9c1e10a214ac3ab052a0d32726c40b0361392607192f486ab062c179917081bf0a6c1d5835481b3037c06c4e41825e4da271ec38d03f238e67f3932b219d38ce0f280869c5f077c1984d4d819a102c6a64e2b906a202a713cd31162d388e38c87dc9c3f43ac3d090ee9c37) (q (ReplayFast.packedGroup 6 0x312c59d838d0ffe046488687491c1508d665c807f04690f865098c9c846b312c0a8812f059210cc64f81c908260f940178151234a2e042038149030a0f8453b8a7319760e348888813102e2054417880110964d9408c8dff046e0eac6cf834f0ea61edc3c7878b0d821d1c11a939b03be41bc8068f28993f00a45dd4ac788f629fe3119082825f05448d2812f2401284e30481190351284678081ac825f0e7409748ed88aa469a387c2d9177904be0a880292746061c1f792a30e1e0bc420c92a911da29e453d81cf274204ba476d3a325461c3c0a8802911da073c09791a5142504be50882f102b210641f78187066a04bc094819b147a194c6f54a3d804e0364120928c9427284453f82f107de10640c392a92741284620c81d926fe06cc0f248eda7464a8c38788ed02a200a40e782f102b2284450983ef0832061c95493a1066a0ccc097812901b2009c1208a3c82b305649274a3d88320f3415e892303fa021c95248ed80520b7416c8ba48e1f4a8c0a892010e260544951870f0782073c9008e8f260636e2387d2a30e1e31cc62683fd00522ef41c58b4510be200442e88331aca37dc6fe8dfb039e0f4c53d8a7926064e8c1f7818702a20f3411b82410fb238bc7ce8c9f023204bc09480d9004e3f9c0748f0d030201a41a390ce8e1f4c0c95181510e1e073c4768713078246bc0a848eda5464802387d30325464e8c1f7818702a200a417e92a9039e31c46b2870f1c0e0cd4199812f0252067c0cd81d7274a379c900862d158e45d47498d7101b24d8c2a78e408e1f00a46b2815107de061c3948bbb1bce0f3411b88ed240218b451e80c90e1e1d1c39d93b69bcf379c6fe53bb8d0e1bda9dcc12f03d60cda9dbd2a90cd236dc50889f105b60e2c6fe53b594221f1c53e53b3942629fe3e38a7ea6074a8c9818150a763090498c53af83b6076415f53ad89aa051a9d5c3ef1aba04cc5ec53a9a4920d2a9d3c3311b7607c29d2c68b0ded4e8e95181d0a7430bc43a3873b1a594aa63ce92a8a7371c2c3888668a723154c30084550aed4dce0ac8153004d4d4e0728b0322da01cc15e52a382a247461f291ca9b83104c1f29181066a0f340968dc09b3f1e6c6cf519b85b22eea8b6d16d05850d861b080bf002a09049b9916d857a3e8e35b929c9f132c6c59d4f5d87e24a2a5d9c60123a10b8e1718afd014e2eca36bc09b0dad36ce8c08db29c834a8c7ae80e901e23e8a6d9c60b030e4a8490286cf019105460a88f911f112cae30391e90dce4812171c0a5165505460a8839905c535c66ab80888cfb18241f78e4085c745b48cd88cb084600a47c481bf1b660fbc1718d71177a2fdc7408c4d00fe19f477e92ef25b2327c7cb4d7182a245b47c482fd1ae14ae697792d9035135c60df8d70a3373e248b681bf240145b60a8839d039d3e260a8839d03a10a6e14d88049a93156c2f04c498c120fbc7c48d4918920cca822c52d0a5613548cd503d883645b251ec18722ea182451e4e3d8e9218148224bd99b7640f41984151a6a60fbc0c393910f32054430592a12736108c06491810d9e48120a8d3911c7a073c6d180291c7a4e445ec82e702a2073a8e9c41d257136ee198868f06692f669c880291c7a36cc9cd82e717b2474c6d18dbaa7234d4c7c89390a73f106c1bb4c37871a30da9cec07502cd4e4671e92009c5f0fbc04f819b1c5d35061788d409f733ee45df4db39b664e445ec539b9c7a073a822c13322d138f69a981bf170200a49a983ef0e960b9421a841117ea033471e8c4a9f7320641d64f9b86661a2c6f5488381521b7c7dc8faf1d5a08749858f9a906f02a436f82589063205440081808b8305240fc838d208913ae12d8831106e170444184eaa73310d49cbc41503914e4616a82cf174938ae715825aa71f10940e85371871610a29b4c06d02c120e6052823904a90a6e2028839108e18ac14d53678c4e06f29b2c38d26b701fc0c05353a6a607429acc6010a094d4e0e4841500520f9468dc2e5086923b61f08cd311da346a9a2c62702ba06f219fc795067d313e202840d189d0cfe5df8813102e1f6441d833e845308a486a4ff39fe634c25c1c40b081a2e0a99ecbbd014a2cf299bceff1dde08a478253318306203298ec5d90b9615e2988cbf7160a2e3c72880a5261b202c41a8258a02f139480b53099016029411c92f9906a09523a5c2d305b22e3a014c0290e96331c3a18028a5eb1b6c950474b8e960742970d15d020948e62f89238a587490c005923aa5670b746384fbfa5b200e47df51ff912a14c28c8d191212a47fc78a5191a322087c115907ea52b17c41ea923982460652911d3190e22009c10082c69b8b027c6e281bca43b019403482bca40b1e5c55880c90c5a1acc74a4dbb9b7630da197c2dd05a62f6213bc3ed065e09dc0d451cb882610d28a9d1530869455e98a9157010d464677882131df91d2e1ce874a9fdb104c7f1c2e108691d2e7f684151fc606fc3a5510d9676048c6544d33a5de00ec00b81388e9700a43a583ed118e1d343cb818923021d0c5548d330f5e1ba413682f505e617142e483370272004c33487910d8a1aac35790ed8a9e149a7f6cfe300521e5c1f688c7085a07240c3860b198e4a8437482730f520c7c0d44fe387da3f8c20a84349fd71adc38a4fe3805237ce7c881c88ee718a48de87bf0e0e) (ReplayFast.packedGroup 6 0xa6c03f8afd07260b640f08b8e85370a5c61b802907260a8a14bc29b052e10441f38fe2967b010c477c68503e51fc639c91f4854b0a943f8433f8f161a043c742a3a3362eec61280a51bd50a6e14b84110536072465c8b3b05ca00a41518c25067e0a5a41cc07f02421ffa19fc5f70cf201fc0908cf70ffe202c40781430ff223bc5398a7707c617dc57180cb01fa040c04f80a70a66327419f92990b8e18049c4927885470e4c61b429f85460ea414f433f8db61bac37887a51a4620e214dc67900520a6c6138b3d00fe0e4c5be429b8cf20a5c14d8bf5186e2cec2088435079e2bc44058835067e2eea5c7cf0d1b7e423241cc7290f150cfe0f0883885370a5c208919e852f0cfc0148297053607341fc8ddb24012c4638788a08e97049c99c43618d021d4214dc33f00520f9c218829b067e10c41f3802906c22c4458b8afd070a0b640f0908d224a4b1470f436198960cfc1d783b3052e0f9c218836100520e143a5807f16fb3c340908dd1203d2bc62fb8cf690a31e84186474b867e0f9c8cd436180522e6416c80a519663e7492b8361211a002c01c916d1e1a08ac10890e9219e1ac46d3470fa70610a214bc29703a10eb63a28790852f0cfc01483e708620a5c14dcc27189a0e143874297867e0f9c3a5843100520a5c5888b05162e2bf420281f9070a08e471c90cf1bee0eb44658af0852f0cfc1d783e70e9632cc0c18431079e072414d829717a22e7c4288e26852f1d2c5c7840503f238e48678b7d11960a5c1d6429b8e9600a45ff8bc7053607e48c290ce977b0f6c2f8812703291c3e613870f177a4cf46f5c1e11f3a495c8464115822a0bea6f3c03b026d34de2038d36867f0cfc0e847fd883e4d4a19fc33f0052104c21a82e10ffa309c59e8c4d177a4cf4177838507b607840908b5103211ff619f8413086a0b8416487fc98530f746f38d308ffb312c3fe8c3690a702949868d308ffb2eec0f08b3b1776214c3d1c0a51a621e84986433f867e07423c4c04b0ff90cfe65c80290f121d2c19f8bff173e2f447138b1707ba214219fc7890f460b9419f429b971e07e43a5802916222e64614829b1a612e3e0148bc7171e2c1472882ef07ba07846f3c12116a32024421830a867f1d2c21a83fb082e105419f8b5121de37dc3d08de703f20eb471c90cf052e2df26f3cb8f03c24c423c4c78918952cfe6ab92ee8f131e8c0148cb3167e30dc9cc842d039206245fa87a10f1207e46ea90db21be09b41319081079a0c2480d803b24493746977803b002e04da6e0c14f0c2e0d3c92481ae9aa7003c17d4b3f8f4632cc0148d5303f243843c4d33b040a1ac43c447a398961e8c59f4d6583c22eea59fccb90e522cfa5c1c84310292cfe59d8853986e0f741c282ef177607845c18d3090a3078498443ad87ba1e4c1778853075a2144425916123121edc59f4b83a63e20225a8c029184e2c445e38b51173230a45c18ff2996700a464fc38d07262ffa19fc029070a2c445e38b51173230a40c183df019a08e419f47a383a23fb43949397086a0b240e48c9f046e098c3d1918501921c046b2807f1965359662587930052354c20281f9184a0f741c28dd110a1354e5e38b0507ba0e14655c2ef0bee048467b8c4fa3160c3a3d1ccb900522fd46278c4b245e1e4c0fc8c2507ba0e141778dd121be1d5c3d1880519ee2cea64fc189005232ac0148bf5193e312a655c1892656080c03981bd002e174c85e4c9f83f230941c28dd5079a42e486d8c73801e005c0434c378052309239ec7450cd11cd6140827d0e63010c77a4643803e004406042a9a22232ea153c7350c861cc20dbc3d304ad054e3848d52825314c423d854e805304a47c8802882a31b44298402983a20e74014412f801604e2014c12f05e204a4014815102a6182c3a183f11f361eca0a9c413005e0fc43cb82f1079a4aa48c081c9186e471c15482a70e9a07941bb9345036e054c639873d0cb2193c35c855d256a1e5c99985e1099e1be2639c7c1274d30de1f891ca8e7b0fc4009873d17b30cd4023833294f7066c5ec412f82a2104c09483f1005230dc1e08a7b0f5e331c3d685c50b92181c0e480e5110604ba624c0150016030a61bc12907e200a453d8f9b0f5929ee3a18128947b186420781ae9183103c460488390ce1e42403d25d01110a764038b44846b0e5461b412fa3fe0b1a094c2350732054411a82f1147a0564441812918e607441f78029031229ec53c812f00fe4eac1ca8cab053a471c6b28cdd25de36ea51ec1cf110704a40a8823500520f941cb802f05e210649548a7b14f2106417893a11bd60ccc34287908253312444182351b464ed49d9930502a20bc41cc81590312106401492a903a24e846f593b9066a04a40cd8a3c9893220c0a88235025e00a417883e5072e10640c492a9189205640df807f193e37ac19983350ca607ac9778d71238e37043e081e49ae333e43d08cf09107220c0e74d6585e2106495481ff054a367c3344c49a7763e6a441c151046a00a40e482f108320f940c392a9072e4eac03f8bbb193e3e6c6f593b906660cd4342819b1892220c64e4c9f8e761d1c178841914ee29cc6964571855e15c2235c62d01ca2c0c267871308d6284e296929f0a8e432211ac23500520bac097482f87fa10a211accb900fe04bc2198235037e054458181430052)))) (q (q (ReplayFast.packedGroup 6 0x13c14148c7930a27644df89f314c2102c46340218c86305401088be89bb2bf40ef42a98866077c6d182e305c20f9c01482971aa6241c64f813b186e0aa426e42e385c60742463c2ef1b810b8e17181c8861b044441c42e3861a0fac0c481df0f32105c8c08b2b018a0b8c55880292336214446384351f0a1e0448382c51f5204ec53b83091ed129de60d85a71841231e0ef91a505c920e639182fa903f0bbc3d2c4071b810c369c78c7100520a5c1c0919b19722cec6128bbb061a35941f18c29014a202c1d592f88ef71a1c3a8477787e61dda39ad3152081077e65d802903be309238fc60507e602e45ce425580e646ca0efc25503be109416e840307a2480453b8a7307ea241c1c78ca90852217442f87fb10022ef459d860b198e4a8438b873f0dd219a403f81250b4e060465885b302861db42cf847f191517060d490af04f515462068bbe89bb137403f8ec889bb35d47df901b1ed62f9c0538b0503f22c5a1a6c2ed0e52309a154c1211665077e63881df05520d3412a83e7037e2e04483922f1952312c1c2807f024a20c21a6c25525421ba4663868707ce231c64e860b0f2e061c16482e104c609cc5fa81bf085a06a4206807f170235441e6811907261864573871f103e0f8429b8de30286052c645847d19621dec2cf42a999720f740ef834d037e2e040c28795081e09541f38c4d18960bbc15488130fb208dc40a884b070a00a403f883121c2046409287530eaa32a465886050aa645a42bc81a924b24b0439a434d83be06fc5c0807f04aa0b845fa840d177e205c3fc82c91aa203f404f861915ce14cc40a884b100220ec40988e9030a32e41ee83e714ee29cc3ca802907261704625841107360d3464e85f309c613743d288550e521cac2a88ca90c0a420c2bd8cb10232052c0c0434d8eee182486286eb2686046457b81811a46050c3c583790aea32ca0efcb3b03be20e41ed825507ce231c64e883d1012200440587f9100a204405381830f2a48bc62582ef08121d5c11b82a9170210549a98679069920e659d83db04aa0f9c0ef88c7193a20f4404880110161fe44028811014e0b241708bf5081a2efc5c0834d882a048403f83930302360407e41df967609541f38cb90bee077c1648c4d18960bbc1c284090e962f440e48ca916a220e4402820d02860534423834d1b4e32c20efcb3b197217dc12a83e70f2a2c6c6268c4b05de0e142048b7d03be2d425bec38505de32e459d83db03060f9c14b842b00fe2f440e48839100a202c0a1814d0eae1fe465882370c4e371413d4b1b88660a5a12ac02904aa3092186ce611971095612a83d1080610948cd9201177607841c7842910ba1fec41988411636331c95087290db60c341d581b696372eec59d8f89014a324c3a08b7d04b1214e2a3809090a3449496287ac84ab00a412a8c24906f4bbc01d8017027920c6204861902920f8641881ae86231dc40b1425584aa00a46388bbb03c20f641888c4b05de0e141f08cb9198e1ca4186883f1022214a1f0c0290622312c1c282ef17760f640f083e92336214c40988331082214441b830b013e0f82428c3d910662104428825890a706fc1548b8086232eec0f083e908220e6c0df843517020b9403f839310a6027c0548c9d0c1206a48668ef325de07f4033831090a7214c92b81ed007a3a92429cef31f0e00e498591f70623410c438814b196109568cd8029167630946388bbb07b6078412a8cb924923984625885310120bbc1c287a1263d09565dd80a5005230941ed83eb120e32a458d81271016202441a884304b2095436d83ab062149261cd8296a45f0fac626c411189948b61778c26a44b0fac483521b87a20c3a902c0cb025147fe023827aa3eb057458151cb808a49028d7c7630ab216628d3cf15092e3c428cfc605028d462e62492d4a2df0a241a551678d72486a8b0c5370209443640a884b21c143be11c83d90fb14386177838722cd04a631181291a2d436e1c3830ea17b1db4240859e860302e40d4425790661f641808256a1071dc43c5506fa41e1d4238bc3f50e2d40361c18d949fe70fd41e64b1187062c427f1c2930ead3e6e13d86cf1e031a2c37a4c2787b6309c5de4e3988461e640c491811c72465a747c76924e939561c184289ca30e1c1a74e398dd24812422c3db030620fc422875722c216f467b4ca58c5a2ac43918ca49c5f462c67b4b5187b604845a88cf69c4f010409b474b87b62ef48c5874a8e4b1c942ad82fa9c3f497437f4e0b85f20dda703c2ef061937fe2e292f09bf748b43c740258cca009417d4df7803a003c0604deb803a03026edc54f0a512f461ed8bd1197137461c3830a86231eb43948310852b0a543dc4dbf88f6132a599c1251665369e3a9862724e9354e1fa88c699670be43a84c4f8ee21e3a53cd3b514f131361cd8434920f180c4834c27824e313a60ac03901812ffe327871497a304848b74bcf905a1bb630386ec978f1b6c9994b9f87d61eba376c6ed0e7e1eaa06ac60723d21ebc37386ed01a92e663578668971f1d043d54b7d8db61eaa406c2ef101a2f3a57ec41d1ca91e8e3918d528daf0acc17342b7856e1b5a151c80510121d5c42192f6849309243ab429b880210a214bccb905360b2414b8c3707262cec578880b101220d44218bbb07ba078405287a318290a6e14b8029186e) (q (ReplayFast.packedGroup 6 0x4bc6787848b1e214a7e78f848b1e41422e0f0839321193bae94f86850d8e1e0c3bf908b1dd53c263b48c9a9df7323c3b48c889dd74b4c3d08efb1e56083c0bb8f091f1a3baa969c085257b01fc56747ef85e21fba95ac5d70b9215da959cbb70dbe3252955cc2d0e5632ba954c61b2369437e2e7863c8a6b437c567853515b1437e29d853918f5429e3e28caea1171b1c0484227a14e089c10d908aa14f429c10890dea54b18042bb529f8f061a14363867f254a024494f52a5a54a05fc85352a5844e084486f8f8d02ea41b294fcef91e4e083c7838f8d253d4a8e4738771112904be00b812ea2a70f9c8a9529f82ee3ba294cc5f922a94a361f587aca4f717fc0d452798bf245a22c0d38d0dea1e742c0526f91c24aac0d7524f99ee4aac565524988421ef2610cc210a55464e1cc919296b717d45ad4dd7883e375a24dc05d0935013e1fa804e8e070fbc381523d87b64df21e3c0dd2761090e3858242876b0f1c00486db076a0a02553d3af154d2ec61ef8bb0a42f01d499351a18b6a16c462b4bcb88122f2a8cdc7710b312f5620183ff07fa2f52892c3df032d434e789821121a544362e98528a1ab1a3423650ad88022b2a854c073249939360668e4c9d57390407780eb01e63aaa852c5d30bba14b2844c6230b353a6e07d80f91d352e3e2e78b8e9af301d42424d178d7a19a217ac1dd05e9308668b84848a07140c61042f587820bd46bc4fe99f1a166267fcd0124f633fa7d4c7471f512f465e884669f53079c3494f898c9e1212792c5d70b9215ea740d2d30a6139e600e800f0185398608781389b9b08341118f029b4f075c6d34dc58c161eca18ad191062a383466c8dc1843e373a5e3cbc7254936ce2e985dd0a4d04b600782f3025a4e9a6aec3ef1ab935060c48d40978f4af411682311c59274e4e98bc69b4f076c13e4d998bce17945f14d8f8d161bf26c5c6db001136062f385e515a935d634086850665355e34192e498c716c42d58c629aa317ac2f385e516512f460258bd09a573a9478680f91e4532ee1ef82d7176132ce7558f4909ca3cc25dfc5c5177d274e4e98cb3043208bc77f4cb393a63c1410a8f2499630bcc1e282f524dd32a691e8598994b11a40088668993f327c48482cd1209327e16d82d513252e261928b88965f17a42f585e7165d2b6e2f485e715b50036006800b01cd324e1f68d98966f17a42f585e5166d322e73c911e986f1fec6774c298d121192610c6891b1d306e1798338983300ec19c4bf5807a4a5a18ac32106292f9e5f38c1917ea084c115933698332f9c119821d266d2fd6779821f21012f9e5f38bf5041e089c99b4bf5a1ba08447924be7a14a422410d8ef697a30fb402280491a552f3e1e083b306712f1e5e390cf21aa08cc77e4bc7978e3c5410e8f0c978f087c10d90e896ef163c29041e580da01bc0f24af5814e2bd2556c5e90bce2dda550caa115592e2684983270af92cee1f78187230237341e64aad96762e2416c8aac95430b745504bbf8b92149a5cec4052311197e32f8244971f175c2984aa185a20b5c5504b819e1a05ec80f4b7d802a362a59dc2d315892cce2e387268e7b2ef49558d3683bf102c0c281de8e731ce439e4b1b8c062e3a373ca710c522c6c37391fc965742a43db90ac963703545e78b17875e1efa151c183024e0a8c5de4b058866402253bc6870df113761c284dc906317345e3800889bb0bbc0908a7709ba08444184a7785de0f6c090911117060c2a26ec40f02921372530c02115d1282e408920889bb4ea488841df9022211c3ab81ad05260d2a014c68726a21bd2012c45b0aed008601081cf005213740ef84170c521efc3a98021058a00924f9c4072219276620b90b6937f161c7f44235930a4da2012cc2518962e0465882ef070e1e92010c1df004200940df842300524acc6d182c5046a0e7c6258cb1029a4174142807f1e191e8e21181870f320fdc6d9402583be108c31680c9156200840c38799004a0ba4175823b05660fcc1e681bd00520b8a33cc4231b460c36162816685c70db4186426587fa2c42012c1bf004307440e481df0f320b8c1f38417031246045588021005200940278761183222fa010c02103be105c17183e7086a00a41cd82c503922ac43b087670f0200940ef862d1562105c1f3802f0f32469433c9185137e0992133ce6b0f4607ca132c1bd061a0f341328285242e3a0403f8267040d26fe0ef80c90e0e038415a89bf0d16378a4dfc07f040e32e2012c02105c60f9c0ef8417086a072455887830f3200bc8c082c5073600a44df823b04fa09ec8d083cd057a009441c8ca5001e1bc491d49bf83be032420b8679230a46446ab8c73012246ac043875d007e231a4c2c01d002e039a390d1750e421782463c5250a3a130a154c82b0d1e282a14bc1dd004600640b1837e8043074421982e307ce077c20b80290f320a5c26e804f004209b412f81f326661eb400785cd0e6e0bec1e6402183be105c85b82e307ce077c20b8297009e0b8415484dd230a00a43cc87530ec2008443d9181118e26fc45f48c783be0b1401488c7117d00860ef876105c60f9c14b804f00520aa426e82e11aa6261401089bf93b20e144f9498583be1d843a982e307ce105c14b804f1aa60b1401488c70041013e377873f0f5900861f384170f32008445f81db2302) (ReplayFast.packedGroup 6 0x172c2ec8af88c97192c98b800719da126472f464b800e4c5c256849719c907b603c9092800f121c00392630c9502161e483b703da07cc3458280800f021488a8487095a391c84983890fae01e473f80070ce600ac7424389a22a075c3488d170163379410b8e0c80f317742e587d70712142a003c4ad222a02147238e530d6a3a0c2e9844103ae172c3ce85dd07961a448b38e891a2e379434a8ccf048e121c74990930f1201e44368e7f1a4a1b3401580071d0900ae85790b4800f00ac0ea855f09b60bf438c87330102233446887d30fd6001c058464d9f0e3802325c085222a121c6768ce10f123a4c325866f0e9233e2325d11519da192c2538ce88c971934325808519c2075c3488d1719aa121c749855f0f120bf488a8ced223622f4469821d0e6633741938cf88c9b075c0428ce10d22345c66a81d51ca61ad467a85d30882172c3ce85dd0796459c67e8695090e012c88a8ced094e33a403c911b19e222ec366864d0e3233e4857882b19ba05f4664511b9ca61ad467a909309b6333c1238079259a33c288cccd504323362042c4a1222a0214676848724c544560eb868517313fd60168ff49a2f1e743cd84411a2d1b762c2847080071b740019210891b123413a44a58ce2129495750b582f635ea5ccc79d0f3611045cc50ab808609ac920509f8882459a836c21d1bd13ec6272844e9f0f1e743cb8f869df71ad47298efa9f0f09b49d24f2b8a3233d2784cf0919c2126471f4f098916128c6724efb8a32390a775cde100c6396a729c79d0f36075c21f86910cd137e634d869d1bb936a6338866f1ca5359657586df15b135562c286a50eb532ee55582d7158932e619292569623239c2888146917310041e882ef0852077c42d48918f3237e2437c0370fdf1ab436447e187e217f494547d1882e1efa398c4cf1aa91bb619387308b5f1dc40b0438984d6333a0f1c26b1b510696448858c8107139401988b9254d00de04186830cfe1a1436387830efe06943f7803703c6316c1c48c3d0ed616a63e38c8e844f0e3461c41e3810600dc1ca838d224500de2d4877f0f061b1c342867f0d06020c0d287ef1aca00dc0f1848b0946089c63393790fa21e8479392612231089e6b284490b5e318201bc77f0f0619fc34186c70d0a020c0d287ef18b600dc64187c70b4e3bea0f1c77f0f0619fc36386850d06020c0d287ef03c6169401b85a9066e1f1c7c3911519761bb47848cb883c716a43bf87830d0a0cdc341867f006e3e1c88a8cbb0dda325201bc6830b524de43bf87830d0a0cdc099855f0cfe1b1c04181a50fde046417e866b044e445485587c7006e122c251911b24c23caa01bc03707ae2c9c2288c8f10de1dac47087e1187a1fec0f183fd10ba0b5c21442278d0616a43bf87830d0a0cdc099867f0d8e020c0d287ef02321e843e38f871df62c44593876b187a053483687ff1f1a089a588c5ad191d16a63bf87830d8e1a1433f8683010606943f785a9180e3ec4588877f0d063bac2be86c70b523e1c6074eeb8b52020c603877f0f061b1c342867f0d0606943f78c1d213e42d42b08eeaa16b0e24600876b0f8e4aaa84fc6c70b52020c603877f0f061a1433f8683034a1fbc5888fb1871230043b58c718f8e30b2588c6c70b52303c0418c070d0619fc3c1877f197644543768c168b531dfc3c186c70d0a19fc3418083034a1fbc2d48b1118b522860a688a096230f743a987c7191e3bec3b58c3d07fa05348bd8b108b531dfc3c186c70d0a19fc3418083034a1fbc2d4857d1f62427c85a912118e20e14891cc390ee216b463651218f061a1433f86830efe1b1c04181a50f421fba85aceeb060a1e8485a509f87261f4695a8cbb222a318424584a30c024d6488d8f2b0fa214327d8c77f0f061b1c342867f0d06020c0d287ef071e3ec465d91150dda122c25187c722363cac6518769207d3ec63bf8683071e15f47c3c77f0f0619fc36386850d06020c0d287ef0f42444c638c48b0946446495f8f268ddb122c2518f868b531bb404185a918ce16be2d7899518e116a63bf87830cfe1a0c04186c70d0a06943f785a90dda0e3c24584a31f0e1e8488c8f270f8e40fc3b492aa9f0f1dfc3c186c70d0a19fc3418083034a1fbc88d8f2b0f9640fc3b48995240116a62d48c67071e359677591148ddb1dfc3c186c70d0a19fc3418083034a1fbc3768c67192a0e3c65d8d651dd71e848894d658efe1e0c33f868319761b1c3428083034a1fbc24584a30f42446479387c7207e1da465c4cbba246445424e848b09461394890911b1e561f447d846ed8b52112463087c71972169478445a98e5644542d2838f070a31b43b88c38834b4a845548b1b009e1eb437687ab0bfa06948d08c70834b16a45938c0f19062eb463d838f024e07840559009034a3e1a2d4c5a9071e0e246128c010ed642ea2d4c5a907fa32ec7758d650b5e307265dd0ab213e158459a8bb7197632526b2cd65184932e66518449195d16a62d48c450b5e312a2d4c77119724bdc7758c230b523092775c1e11aca16bc5db4cb9875e0ec486488e706e91fbe34186c70efe32342da85ad0b6632e465a92991959020e341867f0d0a1b1c3c1877f251a3bac5758c8d010602443f7929f0b6a16b42d98cb9196a4be465647ef87260e3461587ef18a14be62c785f90aed4bde84f848b2141))) (q (ReplayFast.packedGroup 6 0x2ce72184e50f421ca472185cb0f2e17642bb8561192d02560158e5b222a39b472180070086495c0f882fd0d1e39dc04a8325010a35da04ac02b1cb64454736850502d1021633882750fba465432393848057001c237802b0a0a1bf426381ef1cda1a6c3388a5b1cee021404a80b31a42495c0b483251aee4e1c24641699c5208cc1178ce902d23822059c02b0a0a1bf426381ef1cda11bc52d8e77010a39c434d80070ce24e1c2254085800e022c345826d1c1208c4117821919d238a46f0803d10b22be40428e7b153a35da04ac2470dfa00ac26381ef1cda19c40038e71012a39d436680b31a42139470b844a8167131c01581ef1cda010c1358e0904620864674930b1bc10256263802b0dfa07bc73686710d36001c04a8d2104d63824118822f043233a47148de110b21adc73d91b71146367204ac4c7005639c412386fd03de39b4338846f000e0f242ee83b70ba60efc04f803309ca112c14088690c9a1fac6f0821f043a33a4714803d11e6352c04a80b3031e4c540de926c94b719c400385dd0ba61a3c6668e0904da34ec7388d2109ca112c43488bb19ce091c9668e750c9a378410f821d14b5339e34781f119ce00f4714823319d13336118822f14b733a48fc8e2883df00ac2378db3098e00ac342846f0f3a1e6c0eb86ab0cd2004c0f7486d8f42296a0f7c79d0f361aac0f785dd0ba61e6438a852902820acc6f08e09042e021c67444c78dfa00ac282846f0f3a17743cd85d30f32075c66684c70d0a1aac0f786690026192c38a852902820acc4368e111bd2085c0438cf090db137c52244c7999a1bf426384df09c200ac282846f0bba174c67f8e7f1a5234e468c44c780561414237800718f6131c01e88ad10d93466015846f0bba174c29481411a32373c11888f319a9346610f82191a3134e6021826b248214a268cc8f319b134166a78d3d043234e267fc79d0f2e3c0254ec2fd1c451bf601585050f3a1e5c37e8e470d0a2a7437a8e4a953b2a74666c46f005636ca54ec86d0dfa391c342802b1c8614143ce879b03ae1aac3348a9d1a32138c5224a9d8dfa391c342879b0f3a1aac0a08dd903de34ec7008217056a3382436c02b08de177488646fd80561414003869b153a350c4368879116e3334700826d26f6392a136c79d0f2e1a2c13686fc999b001c11782311c4233848fc8da90d852a76015846f11e6338410f8dd9028236ca436c05d260119360a085288c831aac6d94543a44e36ca0b4c26b02d1112e0198fb0820f4b64694402b90da150c0838ced005621b40838e470a8633b423784c9000e172c3cb85d90aee3a142b08cdb190a219490c88ab02ea3a246d08f8d1bca085c7068f870f4239fa083c69b0a86001c2258ce1043e08c46ec8e01055e3e1c7278e4b1a0222c490c88ab020e395c7c68d968897190434d886d08de150c264879b0f2e193422588bd8d1e42bc36ec327263a1d42225c86d0a8611bc264869b0c821934338800708961a2c7c38af90dba33e47ed8cc88dbb08c43ed8e18889717642e5857710da150c23784c9000e112c36e8cf90462386236eca9d19e208c4708444b8d36150c2258e91117a33c2225c5d90b9615dc436854308de132436e844b000e2a763cb85610f42321236ec5d90b9615dc436846f0992001c3cb82af0dba33e42b08d7119091b7634d80070dba33fc74b46dd8d361f6a326cbc719ba3e1c496864d0fb638da326c0070bba172c34790af1a764c746b6850d0c9a3452320c86d08de150c26480070bba172c1c08233043a08bc5e38ce119aa2fd47c386410d1e42bc69d931d19921434660864d8ac6139463c4641870205dc6668f8d0f19150e4368007007a150c34790af23f207c454e864d0ce219046b6821d045e358c6b38f87267e09ac6bf8d831a0a340401990168c9b001c436803d0a8647e454e869b1c42193410e822f1bb2380499f8e4f1a0222c490c81071b2e3e3436e8e568c83001c436803d0a8647e454e869b0c812a76716931502ee36822a1c86d0b9617642bb8a9d1ab636342a18da09b1b05dc7164d5b91a235ec2a181711b412a766d4869b000e2a7493e8106953b2a742ec85cb0aee00f46ad93151b1a08746c94d5b807a001c7f585431b1a018c4688d5b2682218a7f5d3151b2d37d62c28df48c9b3884725822f0c993f6e9c3827491a300f41928c7302791cb61188e00894b001c361444b91a233e2001c6710e321b0c459919524661294228844b0e5a000c67848a3a4fa228a667cde5043638b2157c79d0f320abc7f54bf599e23e1c66c4af9808e3f6a4d1d1f90f1d24b6718823319e1234610f8df0917b268c66d486d917a21b4342879d0f36075c362866900fe24b245ec86d000e4af2436c8bd0d0a21b43258f870a8e3364342800707920efc45391a319ea3354466c2bf051e2f82436c8bd10da33c245ec68508de17742e984c1114e2fd4298486d99c219d44368cf919c21a143ce879b0b961e5c2ec81d7117a33f435686690aee35c42b08a5a917b33e467080070e3222f466490bf0ea61e2a45eccf904ea159c43588d31ae21cb2436d0af19921e140be8cdc8c971e743cb86f483c717742e58f8703c61432003c487262e001c3258e931e1114162ee85cb0a0e022c282464ba62e001c784886d0c9642fc8578e530d5a1e2a436d317000e21b43c48f0890db) (q (ReplayFast.packedGroup 6 0xc672803d010e021429985dd0ba611e2001c0850a6614140eb8003012a02cc678868b04da345c88c40e984323352059c06b01d207bc08380e903c607bc0eb879b0f3a110474686b50cd21a3c748856101660214299850509c232520f7c441010a14cc282879d0f36075c345826d1a2e19a435a8e15043237b20f1c4410f3a1e6c0eb8e4b1c9e1a2c35a866881d30214299850503ae03a4725868b04da345c70082191bb103a60038697010a19c436188b3232a4a1403585330a0a075c083808b0d1609b468b8d1104323432059c5cb0bb24c748578576812b000c22080850a661414003879d07921e6c1df85cb0bb2075c73f8e4701161a2c1368d251a2e19a470684e11bca1ad474182bf051e2f7423f821517ca38b42d3875b0aee2f8a001c1450005020e8ad82ad214901c66f885cb0f2e17642bb80948007000c2208085000e1e743cd81d719da33d467086b509be19a43478cf900e23304041937b116622d48ca888b04ea33240598cd5043233641359257064a087466e40b380ee456c0a08cd9198a03cc2a0408399da1a7434c8cd519fa01dc8ad884f178d01c626f866d250a21a48ca88bb11661b0c322869d0dca3354128807722b63362001c085000e05146768ce10d2e000c66c8071198202cc9424071810a1c04299850521564292001c085028a338426f843719da1a5c33687010db611042998505000e0f241df8797078a1764164848d01062fa46608ca101d20afc0218bc700e243044278aa70eb6045c67e8cf9064a000c3958c16828b00f499040e985921c041e483bf058615145f482911a0902ce8ca88b326f502562b087a1192d021601580950166021407481f11cbd03a6342911519ca130445386471cc902160598095010a00ac003879d0f36172c3cb85d903ae051471f8e5f086e19d434280e9217e1d6c6b9857f1cce09d42b3886502d221b433441698d2a1aac35686b11cca39a46ee86cd0e3207543e940e9805605a4362802b1c4a02140eb879b0f3a1a14334802b1c7e08b410d8e051bba078c8588d3b1a8e347427280e9123505a68f58e250d62086c6ee41458166051488a817f1c59051604a8085222a02cc0a28e830d9a391c33a875b1d0a336c2b0886910d622ec46987a10dc21b8c15384e5048e0bf492b8d24828b146404a40b3805602cc0a28e3f1df6393a0a2c0b3012a051401582a903de3994712822f043a05a2154c2a903df07bc79542a9810a19b4015800719ca0aa48ca88b30d861a646fc88591cd10516059802b028a3994118821f02d338141578ddc828b02cc04a81450eb6146474b8169043e37b20b4c89506ca3a6434c87da828b02cc04a8519046638d2059c0950d8202cc3258169178e025404280b30dfa05a434b864b094a1f748ca8233010a19b400383b7078a3884016844b028a1b7468a47dd8d2e1b34462821f0466227c6ea44a5810a19b4003938519c2021433686db000e4654919844b198209ac69d92570d1e0bf467c85611ae20a9a0b4c6fd0c961a5c04286cd0cda001c25288b31162465446181690eb6227c3f58ce119f2112c13a8cc10fba332244fd2d10a891fae3ad9195010a19b4003821f1bb237c422582751a1a358c3eec26b19711d6e3cd8797117905a666c81691b811296042866d09491bf63258697010a19b401580071c7e381467286fd270e001c2258d1d04d61bb492b8e67064a09d46b946fd8466389236ec4db04d6031453d92568c970214336802b000e07bc71f8e051a0222cc8ca92330896218c68e8d7304d642bc92b8e6705fa15849aa4647807a1c042ee85d3252e14c2059c095016607bc323823119c1191e04a80b3010a19b436d80070106191c1188cc10dda33e421b8697000e15840018cfd0432227c66a46478592131e3608bc6891b0a1c147854519a90aa60158e3f000e172c2ec91f91cce09d46b9857711a102ce0158085000e19b471f80831a3a08641188ddd1eb63392042c02b000e02cc71f8e630d163e1c70282a91cbe1234672803d03e60bf41178e2523f20c9473380851ae512361548e5f1f0e0ae61188e0485533e1c702868b0c960aa467282171bba151c8d142a99c0a001c1e483bf007a130468488a71bba233473240b383ae44540598e7f0d163e1c68b8e0d1bca085c0f8c1ef19d902ce28c80b31f0e392c74686971f0e07bc678802d000e1e743cd81d7125a087c6f486bd112a46dc154833d06ca369474880cf0b120ae2059c3c9077e02cc0f88dcf043e07bc5fa41f1843208c466a81ef896e498a0b4c3c9077e02ce8dd8544812b00ac0eb85051cb6445473680951ce21a2c1368d171c1208646f04095812a390c0158e5b222a39b43388007016638a40b48e751a0222cc8ca844b1a4209ac1178e0882d302cc714802b1cb644540f78e6c816700ac72d91151cda02cc73b8e430ce2001c0b48de1112a430419e83651b3a39ec38c86990d8622c446b85890eb505a60158e5b016639dc04a8e4302d207a488a8e6d043e4c846744169a22a39b434e81d50ce210dc22080070f3a17743cd83cb0ba6172c0eb916715f219a473d8d770d6a1c6413a91631ce902ce0158e5b222a39b43cd879703ae1a3c8578d170dba378410e8e28812b00ac72d91151cda141404a8d2102d239c40598ce71ced07be1178233043a3824674933f1bc105a63ce87971b1d) (ReplayFast.packedGroup 6 0x22a074cb4b0167029c89d408b888210fc2548499224d01e6942849f270d01c61ae92fe80b3193c32b86f8809715e491b857a80571b3c5ff86f4800f17f45cf4003800600ac02580b31c52001c2af904d00f2382402c822f1cd9001e025802b016638a40018e530ba60efc1e285d9000e39b488a86ad0d6216641bb817702fa36740bf8d770c7e33a2003c04b005602cc7148007215e05f46bb4007809600ac0598e290006394c3c482fd000e39dc337808b1cea03a4680822f00e239c2074c02b0096000c729878905fa39dc33780b31c5222cc91987330e3239ec35d821d1bc102ce015804b00061e2434885cb0bb20c9c57c8e770af635dc2b287970f320e74058ccaf195a1f1c633408b8d6a1adc3598e5b1dd6022c73d4059809602cc001404b80061e2402c869100961d248e740858eda166202cc00300b21a4457c85cb0bb215ec02591ce80b3000c02c804b0d22473a02cc0031ca61e2417e80070abe016425e84bb095e021466e8e2d1c6e38943378057011638ec35d821f1ba902160018059097612f472980b10d760214119821d19a902c60018059097602c202cc791000601640488e530d2a001c88a86ab0d5a1ac40748cdd1c4a38c471a8e3b1baa10e436688ab03aa21cc71b86730e324842074c3c5077e1ab4358837702fe174c2ec859919aa33f467283430b0a30ea042c17f19d901c63eb8e088057000c729802b0d7214cc3598db2805701c4042802b0d82000c058d1df0f11020e23f859880e3021403880030d22172c2ec91f901050216038853300061a4421f879d0f3616842a1853300061a4403885a11b66000c3488e530d6614cc826807900561b0404280e9020e42bc57c878c810b174c001869100e216842ec8e530d661664299904d00f200ac3c482fd000e02c48fc8085028903a600180710a66413403c802b0d8215944d180e8828b37f410e8dce820f359c10c8d6281d3386410c8df0816302c40428e18816319bc0428e051b9e3874031808b8e324a4491a8732810b329c10c8df51bb900ae038802b0006394c348843f0ba6172c2ec8145010a12fc73f8e5f01161f5c6928e0d01f202c48fc8af91d0a15ec6bd856501d2041c3598e890b32161456e41079bca38341e483bf057e3a0c1478bec81d314cc3ce879b0a8502c60388003010a12fc0158e7f0fae38340a285330d2210fc3ce879b1c5a08542a18de4810b14cc0018071028a012c2ee85d308f20232038c02b000602c40838071010a44541c487d71cfd02160018e531cc6397c3eb86b11c0a085c6ee4071820e000c058802b00e2398c3eb82b880e303a42998003010a075c00186911a2e1b040388107800602c4015869103ae33c467287d702d103a605880030d22075c074810719ca05a688a81e2820f03a40588003020e0e24702822d1c49041e26380e9816200ac001869103ae1f5c7318e31222a345c8368e7e816300ac0018e5301621f5c67880e91c6224b410d8e7f0d6237a2074c0030a66021603c8085209902c623785330f3a000c21f879b0d22150c0018e53016203a40838e0d242642fc0bd8d66820f000c72980b101d2085c6f2822d1baa42fc0bd8d6281d311bc299864119d901c6038878881631b04001878900e24462015c5330006394c34885dd0ba6075c01580b1020e05a46768cd903c6149c35b80e883c733646768d1701d105a629981450006012c2ee85d3115a14a2083c0030a6602ce0598e52816314cc0018e53016202ce88a86408163000c3c4853300f2413404280958e921e42015c07b0db614cc0018e53016202cc1c4802b09960252059c0030a6601e4826808503da02c4729869103ae02cc88a802b8d5600aa059c07b0996345c66740b180f61b6c29980031ca61b0404a847d0995025600186910bba172c2ec90931d2607b42858bc70dda2be446a408580061a4402585cb0bb228fa041caf90af501c603d83c907960efc5e38231062900ae2998db280070214299802b00e2151403b808303ae00ac0388d170cd6025488a8003010a001c0588e471c1a00b426f844f01f60c5a058c1d7005601c468b866b112a025488a800300f6021400380b11fea46544598231178e0d9470e86990d8502c6396800280e3000c015911500e202c410f82311b9d01c604a802b222a000c042800700e2391c016867509be113c434888b0a8200ac88a8003010a14cc28280f101ee353c8558d2480e3000c038821f1bb101c60428095000614cc28284df043e08cc6ea875b00e10256001807b005644540428533099a00ac88a8003010a14cc28285dd012a09b473f821f1bd2151435e807722b60ab46104095812a00ac88a800303ae3834708821f0d16345c6e740958056445400180850a6614141188cff1cfd00ae00180850a66141401580951cbe02cc731826d057102ce0158e3f012a397c04285330006001c2ee85d31fea465410f88b31bba19346808e64812b000c0158e3f005a02142998505000e075c34280b31cc619d426f844f10d222ec0838247259a02547324107805638fc04280b31cc6137c001802d000e19d422788650d0a10dc3ce879b03ae416449180130cd21ac40b48ddd1cce086c1938e248007021429985050056075c0018685222a38fc0598e6309be36cc04ac79d0f360252059c0850a66141467f40958d56291433440038056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc43d785fd0396107c4de4b319316107c4e24add977a2a044838a52954f189474749178ed240aa1a0c1c30f8a275a188c3870716272a181c0110032008c0c48187153a04dc1888161154e0c0c4b581491b2205f46ac4303804600640c4831102c2245c0ec81d715ba0c0c6c483411b552b766b083411ab12a9e011801903120c440b08011030e2a7409b8945139204846b481771ab10c461de818903b2006401181dd06212a76008802303ba075c9478332951707740eb92df13912a160c3879707ee460253dc997024224ea188c37506220dda53bc9dd0722286a533c2d9134d296e1778e50903f0e0c40f4a57870648b2522ce411d563a6c75e80f51ec523466b28aaa919b00548b642c383c63cba06cc2c3275e036200ac0150016030245dc62308f6162a1e7c3cf189622c461c89f50f921f2c6298c5107ee331c483873f188a169c4cf8c46879f2afc4588c3913ea07045ae83cf18a20fdc45d82750c3e22cc2108bd305aa033446687f310222912466c533020602042a58c3c917707045ae88b11872314c466861b0bfe22ec622863d0a9616cc61e48bb879e4d7c62843cf916230e445183cf188e22ec2d38c44879f187c4588c39079e30041c883d703822d742008abf148a0b14408842110b62f4c16a8428879f07045ae88b1187223446228e3d188e22ec0a583cf18a523464588c39038223441eb8b5d157e1f1c6298a451022216c52b85a7188d295e20082c508422f4c16a8d3e948b10048568c470ed24d3c3dd8bd3146203340a181ac91a3187c30d88d118a522c645881c5189522c61f488b118a629142d88c449163295c9508cc70d0e22c2416c82d0f7d22c620b89f51161295e62881c518961f146298417058a16ac6234a458f8a241c6284a3fa356003c90a4a318c3a167c2ce85190b8e18f250cc6131c99284e0528e2b26dd268e23d9088933f1da439b870d11a524b611d80b501ba4c6248dc4cf142523ce30f87d08af715ec640857691ab154c92c48d38c4a1eea468cb5d119b311c0a583ce918b182c9508cc710ca29da461c5fd117f152c97548bd8bfa186c31e8b1b0e8249e48aa91b50092046a1e7c619081e06bc40987fb079e31142d392950b66311c58c8c3d0c3617fc2a5863c879f0f3c3e38c50879f186420781af1022216c3f0890718020f3c1fa8391174210a416d8abe9177187c2fc863d0a9616b461e48b38c3e17f43df882d237922c639b872c91471f1c629470d8e1a1c1c32d4345868a0d0486c4343a0d20d0c82a489f80220064043489180422492436c629240d21a68e492588927124c29e9221260121961fa8717009e465c374865a905b1acc8cb86cf0cc11fae3b58b948fbb1b3c35a865a8fb7483c2b5875081fb03f48ae81968177116405d85068faf186c8074503808a140c236868d0f65004e0098fdc8fab004c65247d38026324a17ac01305e91ef60098b3a8dcf004c373473980261ce23d8c01326e5035600980d48ee7004c9cd41538026054a3adc01324451cce00990448e5b004c45f46fd80264b22376c0130ee51b960098e488dc7004c6ef40d980260362370c01311211b760098dc68d63004c6db469980263f5a34ac013105919d60098d2c8ce7004c691466d80264dd2335c013235919a600992308ccb004c3d84661802647ea32dc0130cd1009e009802686cb0f941b246538c4a267a326c39923b5080e01f846681af035c1bc82028c97042c97e43078f3a1e5c33f86f4860b000c1828db51b920c1c6af43059b0a0c141848d6c843f000c10f822b1b59191e00183c9076e09ec96081448c8b08341118cd48c83000c6e78db10422336227bc1a90af215ec022868d09ee11a22d0c79710620f322bfc3c107660cc22b3c0370d9109660f082588a83318c2a04545801e496a2a1c71b1c15150663285a718d5149e30f87ba80f319c403c4229882208a2285c39723b5123620982e1230d08a61cb87d4844b103c5654221a2be08a41108225041a4372114c48d041e08a2282c1850f2a103c7dc44c7882e1ef20a2c3c9028912960478dcd21a5127e111820d044a3c1210bd081211a085c779448da19e084c8744479827a06a2221cd9521590abe1f282ae888307cc13e4169819a0b3c7e44145800609f2009c013028a110c5458013028a1ed43e4816914320fac483844083df0b840f744438886108c16285ab14cd112e1f2811e888b04841778b511ff208347fb44438c521e6431781c9005e45d430284418b62295a21fc3f5232d0f2e21182c487130e340f082ef16a10d96739843486bb10cc778432582920e1c7e54317882e0b1218ac1491ff50ae61fb81a8855f0e5c82742a787ca0a9a154c6071eb90a9e178839706690a461788397011710441ba401b883a464a009c08b0a96110421f84c50036004c04342758bfa4cba136c2e1231d08c603f8e9c8117022c518422f8ea21e420f8c61b0b3507be209921e8117004c243801b0112022a0f6c499095a128c89441e38916125c79941698cc2196c32986651bc62a2c3e28a848117022c2da81458cc2196c32986651bc5022e21f84411e12022c0b4848b0932337c0a241d589423cfa0b4c08b087e1104784816919c605120b4c08b087e11047848b31028b110c222863b020f18e42f0408b8116110421f81071e5e12447984107893a122c79e408b8946) (ReplayFast.packedGroup 6 0x254447e895d05261cac48b43158046004409b8019010e0e9c4a8829306290e9e0088019010e048418ac1d903ae0e4c10b901f041a406a045c02300220c440e2813703860a240ec801903ba0c540b183a70faa24dc4c5897f0bee2284222896f0736022a222c1d9070e053422248a1886610c42d781cb12dd1f56011801903860c540b181c5107e22840e281c3062a240441f89950fa924061d7841112911f56011801902c624043ea48a1886610c42d781cb114125261fd842b039625144fc89ed122b17dc927490180220064044842f0b5e22840a48387095522864f685ad13c51f56331865d0caa004400c8667003e03043ea8005263a460241fc5f9117d16be0ec81dd011512ae7fd817b1dbd0e9e18a85f913aa22fc2d689cc862b17e430d85530b5e18f4255857886230a2418883150c360e9c4e889cb0bf2228441f81c69143272c144894913b90e9e18a8311051200440118a1507a20e4445081c112e204dc1e589010bf245a439483a712c22a3465589fc874f17e41c8861b0f8e25741d3863c920329643e38a5c9143285418a861b06220a2400c802323c6228452c863d0f8e29743f5876902c224043dd48a1838e478c50a83150c360a2441fc5af0c7a154c0c384ab0af2066c0ce86630caa07640ed81d7132a146c28c85110dea051c1418799077e0b1c47589c5193e0b9c4c5892f019a34f22d7c61b0032008c8da85af0fad12ae32a8011023612bc8088a2708d10c564ed8a1505120c540e0883f07ba12ac4948a63130e0e442008acb1022216c21482d5234a2702255c289062a070441f84ab0f8e24ca255c31503820a2441f87c711420e441ee898f095629b2450c4010806263a41fc9dd14ee286c4c5892f14d20f44321c401095742b4408885b1a150c56144831515010e9e1ea892f0806342c42e87fb1d0e1524523431592b20c540e38a1511d6368c5588a630ea617dc67b8805108e22844fa4315838e18840118311003227444e585f9062a059c3e389df0eba032428e863c862b368c25543118512195400880230cce157c3a8813d0c8624540e38311062a368c4b8899d0956004400c872b074e20fc47e43158512190c48a81c706221954333855f0ea20c544aa899d8b4e29a24aac0230032059c008855f027a2674395900313c225140a6895493c3295c2d389ec933b169c4ea4315851224540e38311062a267439589da933b0a245404315862a27744ae8a5713f10c5618a89498f8e0f2c4ef4315862a1f1c1e589fc862b295c3e383148623272c4a48a1b0b4e28344b889e106221d2e177874a92e307640ee841b02ba1dc41bf49158c860044011855f027a195433382890ea200642ff81c113b6245450d890f0e5620fa48bc07f1da9245654080190046169c4758a630c3e1fac3b488d302c218f4480c5190b3d23ae3e38a86907f01fc0438ed48c8704944ed44ab8f8e277a1d3c1d9203a075c80a8bbd0ff621741ed8391184e0e9c10684288527048c092894285130a249af8a530bfa22fc2d98a2c85130a4c14a81ab0f2e198c32a81db03ae071c1f58ccb132a1be413d8289085a0c0c8c04341a44a071a149c29312b10c561e589608527008c00881370bfa0d0448086210c7a0a4c48e85b3117e2452149c31505250d060118011026e276c1c98340868f153431e4341932a0a4c4ca829507b61e5c0ed81dd03ae0d0405280a712ee267451b818907ea2ef41e6827b0ff6070c1fd82c910ba10a45014341852a17f445f8121002200640448230862b2c6c3a084f90af90a56008801f017e354c32142938cc619544838b1b07ea1be2068c0d111d50a2600881db03ae007c0e380c1086609ea0e5c303153a072c14489cb052646043cc8797052a277a149c29303962a7414489cb12860e340118011026e108c4ef8795083e26c41fe83d5030607640da81b9062a2744091929520363fec7e18805068e3f8a18ac907052b1f1c4ee4293838e0a2654e81cb071a008c18181d903b600640ee8293079a1054209816112d60a244d8429385261e5c4ee87990682277a149c019004605844b581491b25072e0e5895885130524126c1f920ad072e0ed830303ba008c0088a9d026e0e340908d6d079a076480d83db03060bbc00c81cb049a0a240b08ffb029205341a4898f122e25fa144c3fb03b2406c6b5841f084606e44e38fc305260a343ec84aa849b093420a8423143d093600c802302c23fec0a4898f082e25c20e5c1210046004454e8137071a076c18181dd1ada0f341fd81d92036075c8048d6b07b6060c177865d0cce1ed40e58289049a1d2c47087c5100a20244088757108644441878729052a25ec4c192790efa1e2a14ac1d9062a406a144c38d0046004454e8137024235ac0eb900903b2406c0ed830303ba35b41e681cb07f60f6c0c182ef120e0a2439487af0bc617f467b8805102223c4423875722220a5418ac415083e06e44da82931f850a561fd81d920360064011816112e2260c7fd84130c220d2414a896685130f6c09082ef061e309c41f8a0710221054888897a849b00640118a1b082a058418a898a83970fec1ed812105de076c0eb87c70f92072c402883f10b633dc0c8921b0852178c04f8729059209343d7827b1359072e3e3842507f60f6c090818305de20443ab911115ba20243fd884310ba486c21487290512)) (q (ReplayFast.packedGroup 6 0x2a04045829d153a0ebc01a87c7058a2a1a14ec311006a0a74045839911d6186c00c802307961eec0b08a30853b0c441c0895907aa022c1cc89f907fa0a7421482dd125d0d0e996863c853b022c01a861b12b2217442f87fb10020a742a9874924f2167408c8143030201fc4974311806a1da418a429da52a296201ac425038e0a742118667084a022c3cc86550cba07740c487d30192256400c8023125219e43ae86d7084a00d4008801f017e006404389a7014a240214ec395011619740ec866703ba0a743a9877d07322a741d78375062223ac5464311804600640b1808b153a0fb43e38a690c2a26b44ac808b0f8e100c54e83ed075e076400881db003e252405f892f1f322d140d9885b1ebe23c43dc870105320b1c4e2429d8116008c00c831102ce25640ec801103ae0a741f6834313f229a45468755029a414c82d8211010e0dca1a1c08b0f8e29b44fe814d06861ffc03f8932868707740eb811902460ce43a48a5c853b022c01180190622059c4ac834300220064043829d0f8e27e4719892e853b2a344fe89af12660ff414e8d30868729a43e38a6c862307641cc83a706f50bfe1098cd485971da446a42b98c264822093c189024d09261668bb0845b186c31e42098f8a286a0e5c7c9150d06663e587c9151905a60528190827f0fbc93d41278f32108c8c040c78c160ae201aca15062224a2002c035073a031c00283af0822072c09381dd03ae0ccc3a481c514ce24742d88924824f001420a8411006a0ebc0ee81d7073a0ccc198813f018e0764093877f044104fe00c91b0824f049c09f834320b904fe1a48345219d049e878834520d1031e00280350822105c4fe82fd075e0e7454589f90f8a27c40e28a9c806b031c01a411f93fa1f144f84035800a105401a841312ce25944b58411024e25ba01ac035023d049e0ec81d7059607e40f0907e823f001420b8413135e10444fe84150032008c0b08149138e006400f80e702d224ca01ac035000a104c08f800500321054209801f01ce00440938087027e07640eb82cb03f2175483f80cd03c2242a09fc0110032021c0ec8b671209049e00284130032007c20a80e70822004401181d7133227e44e4890d04720b3c91283d9019a14147e8813d05fe3f0208fc9930822104c4d989b10f2a061420a8019004605840a4811f102628f208fc411082626cc1c382ef07b20fec42087d91a0e10ac82e4035800a104c2088417082a0fec01a80c7135a2a344ee898b13f208244e240c7818e00142098411082e0fec3c9811f030a184c09389df135e27f44e383dd04720bbc3ec88132411049e3e280c6823f031c0028417082a1f144c740c7811600142098411082e10541fd89a514fa260c4f889bd0412275a01ac729198e004400f8005075e1ebc30380c70bc6008c912813f0826104420b841507f6047c01a89df13fa263c4e38a4b12c229741ec82ef030a08e40cc80ab024e20146818756806b008c008813f045a25ac4e489cf128602ac01a9124845b1e541ec822d12ee25ec4b78967126e06641778239266108b61ec8795030a08b44a889b913d228dc11c880c845b06141ec879503ae08b44d989e5128a08e40cc80ab024e20148a38f66845b06141ec879503ae0bbc104893f136e2ef409380ab100a3d9c1248f6884130bbc0c2879521de204c888411f800a104420b8415135e265c4b28999134224ec5de8035806a2012002c11f000a1e5c3cc808b041226b44d787c51349082600287971502001408f808b0f32075c10489df03c236c416c89328413198c32e86550cce1f146f1411f800a0edc08f40058022076c00c81dd003e08241f58a85079a002400286db23d2031a104c20903b600640ee842f12a908264d3822d0faa1bdc0ec81d704420fa436d88fd011a12fc260820915021b7c520408d802200640464955879a061c47e80049293029449748fd8022007c05f422d8dee1f5421783e511fa08b44cb48fd87d2004400f88fd017e252247ec1d903ae094c12888fc929307640eb8901049e085c10a8f82920307640eb8f971d4608447c247d583b607743ea83cc8def00248c086f71201245e10c8ef69203227c1f2822d121523f67788217043641fa116c42f07d20f940ec81d7045a0e4c10b88a19e1a0844867422d83b2075c4508217042a08b477748a18046004409b81d903c208341118a7b1d891bde004918107d20f9437b889f0046004409b81d903ae0b6453d807f1d86083476246f78cc6195437b81d903ae425c86b842f041e43aa3eac0110032007c0c380bf000919160ed81dd07ce369c6c583cc8c831bcc1fa8da68b5f10541f59180888b11a42bc43a783b2006401181dd02c64e7c0b3431591d62a02188c2db134d0c1628b8e80860717e42a991690f021672149c929019a2702144c7550f49034e0d581c681170a2432a801103b6008c33381dd062207140e1813701161d440698433086210b418183cd0f320c144ef89d113ba250c4b5840f0c320a4c9378143029216bc4e440d38116008c0088311038a04dc0ec801903ae0c544e8890b0526034c043807f1d923b0c1078ec481a7004400c842b085e021c06943158116008c0088311038a04dc1448019062a10ac2178087074e0484069c1d903b607740eb80d3079a19043228d5e874f004400c80870caa199c3a88023026e) (q (ReplayFast.packedGroup 6 0x171c844814324b217fc3ff8a8314be258c5cb8771100a27fc408840703591c1630d87048e43251c5cb89ea835f061421e843b0b86206c0d7470d91fe39344a0871326951c1623d854b117e46943bc85c7115d0d1e2fd83468363178c45f4197830a10f421d85c31036203c0d880ed032d17ce2fb85f31299107620e84fc8dfb189c8da46ed87ca48aa373c19b23fe04f2372ccf724aa296a371c43b087a215234cc06309164a449448704827301046f581388d2b13e46144345882e0fac30383448ceb16242c2906a8ce7011c477466d84760b1a335c61d0a924c3a332c0631f751986835858520e1197632e8121024a2c9232ecb0d0246302a0a8c6cf02a1118e34386d1004d0016002846281ab001406a4345800a0d121a4c0050691196e00287dc8cab00143864645800a21922eac005118916be002899e89fb00144594013800a004a218c00517310dce002872086e300143734315800a1ce2186c005213d0a5e00287b0852b00143b94153800a054a111c0050d310886002872c842f001437e420d800a13f20eec0050dc9076e00286e283b3001432241d7800a1bb20ddc0050d2906660028674824f0014339411f800a19b205fc0050cd5023600288a4811700143324035800a1982013c0050cb5007e002802680330dc43d74005800a0dcc00c84250862007c011c7a3039d007e00c800506e64e3a00cc005017e243c00280bf0f2e085c00c876b052a104421592d9041a0e344864011a6be04f2002c217002200141f3801f1142007c10b80110ed6006496c820d000a0f9c21a84111b4e1b6c0048315071a047c4fc401f842e004400283e71b4e1b6c00483150baa2492008c011004616bc4874011811a008c16e8929011600d400889330f8e24ba008c01103b6006400f879908421ef2046c023011a0b741688908811b26d401182d3121d008e04682170cba19540ec801903ae24a401192e90d924642011c011004622fc41f85ff0271023600c8023011a06ec0cc8297024e0ebc1864127852e0064011812702c106ee04680190046022c0ee839902c219e40dd41dd8116085c0ec81dd03ae08841988337075e1dfc7ab81ba811b075c0ec8217011a227c8c8408d842e07640eb808d200e4064107901f0f0a1e0c111408d811a075c10b81712081023610b808d10f705c40be905c811b085c046856582e205ec76e422383ba075c49482230116187c58b8338811b07740eb808d097e21ec39483090aca15f44e88a59140e0ce41f787cb006a29ca43dc2170f0a05c48334297883a0a5a3b5c21703b6075c93280048427432c10990e304223d3a109c22b04263c1a01ac373006910c621281bb83760dcc11142978ef21dac6d1829685270f44149421790f6085c218890090f721ec218d1a5086121ee4488217126e088a218c2e9086610c443d88a1112121ee43d8217120121ee43d82e8926f10cc21888a09253224454087cb142921ee0ec81d7086610c418a889f10f524964808890923b05241c58e0e8333066453c490195021f1454348a1838a2a7404545d5873a022a10bc373042e17543cb929b039e0ba420f91808bab1e5c2ea421788620fd41754209883e0c420ccc1990412287a106c1d903ae085c10688a088c71ce448040558ae6118c02a490b8aa6188c2408084920b18140e649018c0a19ac8b448fd912a3fa206ac3eb01a90dbe1b78369079923c617b933491d71d9417c837891ab17442e7920b201623b2458c5550e610eb601b83ac915f238c46e859a90d30fdc6e2485f8d0219fc3d54831801e002c0b3411786c60d5c08b482d8d5647aa406c47b0fbd0836164820c834317440d040bb8c1202ea0f1c49903c51ffe2fc822c8fab0f9c7f6450b8822142a325c0410c951eee1e78b18828b0edc0a244d18dd613423adc00319a11d5e0018dc28e67000c6d846f78646067409d42a387be0a8a12bc3d904ad1bb63cb8e948daf19743ad40df880a037a1a9c3a106a519d620c86748b830fcc2e046998c461cca333cc2917a1198e1e18cb084cb0f44132464587321a62320c40721c116861fa8e3889fb1074376434987d6105c1a2c82d24050c961fb90870de602f43bb90af1a4d0a5e0ec8296862b076c0ee8799082e0f32188c7971fe50a7621083cc84470c5450a420d83b2075c10b820d04463bfa14ac64500090a4e200900d1a6d039e1c182ef243502fe1b98797017e0fd407391812536168432241cb814e0c42073c0bf003e072c1a2842b085a104c20883490c820a5407388af053a008c00c81611162261c149832513b5072e27e81ca8a3f0b5418844fd817e0fd4093837309fa105c0e744fd817e0fd409383730dad06862eb851f0b3102fe008801f0cce02fc54281a1085a0012073c019003e06e407341a18022007c33380bf150a068421081cb86e606ee0e5889083430dcc0e78011003e199c06184cf017e2a140c381a303421e5c331865d024e06ec0dc87150bc23e3c27e91e88ccf0dcc37b87570042199c09381ca8eaf0dcc0e786f786e60d141a4842d0daf2a140e442938526261a333c3f703a1072e0e58a148b43076c0ee83eb085a1682080c613020117562168831230116be16e8a148a0b11ec43443a788320dfa1b9c7e101150d260ed81d707d609ec002434583121e5c2d74311943203343f1429d83ba075c1f68330806b) (ReplayFast.packedGroup 6 0x2ccc32a40ab8c2217a405581970bd6060c21e84390876285c18b8a650c1e1b8c3a9814d034a1634541888f244a1fec42a8a55074a48e2371c5e913b2285a308cafd13ed17a60cb87c90f9617a430881970b562992319c5e914a9184654482c5075e2a0c4838a548be71db43b180268bd316c40cb45c387ea241a230c77104510dc6368919686a71bbc3d9421788be118432a8353042e246c3e141a5815617dc3c98183087a10e421d81a4835f11ec26785471cdd02ce0d9852a815702ac0d780b28363189c08f81bc835f256c0d883710c6616d42d88a290bd218443ca87c90b8606fc4be840f035e050c0a4880d13d517a62d885ab149d170e2d88a0886e306c41b885b114bd0dc62e181b101862a0a165c6810cfe21a2061c6290c161e5c0c38371198e4a8453886450e6e1cfc23185af0bc2157400e800f021e030c06341b18b8606c49af8a8f0b6a16ac51982cb14d506c62e1935f0bd226340df81b08bd317a42d58a6a8bd3103c30887950b6a28cc31981af0286052440689fa8b871f142f485b50b6216ac2e1899112ea25f416589808b8706fc3e285c30b6a16c42d58a55145e0b2c53245e98c261e4c2f481850dc6204c0d585f30156073c49a85ab062e24822f9ca19151246944e145ef8f92285a273c60b09cd170e3e58a2086a7170c398434f86a60d3a2e1c55703b50d2630183488a0718b41a244e78c520d2221bc3f70c16140c06380490ebe11b4344886883631f2450e4197815629d2074c1f906a102ce0108926815721940558a170166071454481c31312022c07481b1113603a453288f30ea6185c3c98185087a10e421d814b0b1a223c4498855103617dc38640b381d202ac0d880b3140216b450740b3816603a40d881c50f6102ce0cb80e9036202cc4468a28816748940c781c3016626542f940b3830610dc059879501d210f421d8619081e215440989950e4110de0c18795087a10ec21b861510aa170c409880f044a26345a58902832f1e5407480ab036228045078615132a28140cb8910886f1e5407481b11456260421b8920832f14dc0cb40e981d202ac50b44378a6e18640cbc5f5086d03a6396861b036210f421d8317038a03a4299863d0ffe178c2fe81c309ce060c0cb8903126a247c49886190f2a4e045cb41978a6e25d45198a351922186420783e3032d139e3ee894a81d324ac18b872d038603a221bc437087a10ec0c180a70e0903a626d85ef0be6139c4b180e9151d139e26d85f3086e10f421d879512b6060c05384e710fa221442b880f0c322a444c645ef99961b6c5448795114217bc4ad48a18c322622074c437087603a2396c1b1132a289439685530b6628e2396c995038625e4396814913ce050c30d92828e5b26540e18979038a06c451285b314720c5c9128a4d0be61e5439645f38be6257c2fa8a48913f186c93a489b94d616b451947b192ae16b44a54103917a1d042bd40b3932a25e2055c0ab132a290a055c1b10156187c51780b3113614cc49591d3038246944fb898913861ec40a48081019a0b545088102913717fc99740b3836202cc517489188d24a62446c5b30b5a293a440d1d720f649ea055ca89015622042fc92ea8157223429987951122220421e843b1312061430c890726be2c6c1fa895b0db626a42fa80ab1f8d224654487c7150522360d88a2f038202ca440ca5510cb06c42d98a2e8fbb14dc47f47b187fe10044b440b392b624ac29b80b28f57119c232800b1f111dce2328c290d1a1eaa306c1ab25f5166e1ea8391260e33da276c42109f909960a682648363152c27681b10b36230c4c6459b8c4215a42768a828ad317f431e44ed8b361f1c30687b10ee61f740d884ed13120f2c53285a714a913b62fb859b086e10f421d8a5f149a029c743880b1012048c440888d0ad21e8427647dd836217ec997939313211ef6178903c8c1b1dcc3d885f90c7a06c4310860c8f631ef42cd81b10f6207043e389908f631ef43d889628f7b06c430f863d0bf217fc4a989390796169c4ab47b18f8e166a3b9c59b0ee61f1c49a47738362240c21186210ee64ac448f47738b4e0b14490459b8ee6070c2cd81b112051dce488859b8362152c2cd861f0ee625cc21187b1256228223d8c5a7058a283a3b9c1b103862622395c7fb1695166e2a581b11186285c2cd81c31319166e3b981c3036226442cd897d0bf218f4306c3e30bee060c3c9843d0876183442b880511aa2d2c4bc459b836217dc0c18793086e10f421d8b97024620144048857111a183430a856913021ca4395847b12da46bc1ce88bf0f161e442e388e3177e1dc401b859b052a08d22f7c1830bdd1dce0d881c3038a24e23b5c3f709f902ce21b843b1d0e17d405941b1918606c2390cacb14751c1644d84e68bdf10f421d85f5014e3f1a0d8c54b0e0a06c4541883f0bde1c845378a4f12ae2e5c4028811234a26ec3f5840b13de05240d680cd12411c863c98185087a10ec30b814b0b4e297c4a985f710ae06bc40284070fd61c822f7c7930bfe071431e860d0c3e297c5378a210bde052c20081ae83631c145418793030a10f421d86190362052c41f8a4f0bde215c4028b9712ae1ce62ff88be836318642078a830f2606c40d7470595061e4c30d863d0b8e178c23d908902861c14396c40f0c3206ba382c7050c3618f423d88e30196)))) (q (q (ReplayFast.packedGroup 6 0xf2c9a78769058a194c2cc83b9075e0eec1de86b50fe20f3c01389050da90f3e3a287870cfe1a14174827c83971f2c3e489270b8632f41e583cf0a3e072a1e7c3cb079e072a49dcc770f8a31d2493c9570b62319a28fc7cb0f9225646e983ed0f9646947c882c50ca62fe45c2893b0caa147c04f892692b33e4465e41cba34a1da416286530772072c0d2c04f034a10f20e5cb4117f232845c282d50395255e4ab8874879f1de48d28a71058a194c1e783fb0e0e17545fc8c2b170a0b5450c83d12019255e3e483cb12ab16c4657453f8aa614fa4a0cc35186611246184909898600fc26548d38c46374c3b488d30f7e0eec1dc83ed14e2195449981e7124e25048b24667a4ba1f022f1c4650d1a199a268c47b1985117e3a7845e86e3154c2cc807524e9075e1b881d68107178c3138189166e2cbc2a9939109a22424041831492131db448449539d2609fa104c23b04112546021923a929f2a4c5648bbd157125360c58d4886a70fd439f83528e970e0c3a544d38b622de205bc4d3016e007a0b9c173152a048455d494b9d2649ac141494989961314341846c928f08fc140429d8f3208ec14e4945850209fc0238668928701b48d849418f3209bc21082e8927f0f2c0e7493b8a7224ea0afc15f02ae007a49dc7cb194124e6305876d0c89236646c9314926f0bec32c929c8f7b0e643de49358b8e2a6a499c6f10dd6009a269c4d3003d07e68dc81f891df23bc3c484c892630ce43c083308fa7366c3e9492f8f0e0ca43c7492b9cd61bd218dc003063524a626c85f2924f0eec0f382e904f5231638a802b118910362068bca924b056c08f8669013913de26b80bf09ed24860ed855b0a42422223cc5c70ab611e2486d281121a1c5248fd1d90076132248ec6c50d8e009a48dd0bd0c8924462ac859c921f1e2477a8576921b0bec73544d18daa1342484c553062a17cc22fc45f2549134e33484d292071e2c3c786810d9124068d7802691ff4b6c2648dda91b302e446ac03b018d232e09e801f016a031a462c23f050522f65c790888ec302d43b048b385ee0c422f2c5e50bce2dc2458cb87115f1f145c248a58efe1322450caed0f8a2baa44dc017001604f2449c72b111a131a447c4c7038a1cac5728021111b48942d88ca6803b00740868f92874f07fc1d345278722048480244c7898e2654293450da30607fc35844c798da149c3958ae5098e326c8d28cb7080617f43f088bf184632244468b390bea16cc2cd8ca70b861432446d35f0b66329a263cc6d0a4e1cac57284c719362fcc4468b390bea0ffc3f0859b184522361ff87e1018607046118cb716fe22161e885511022216c1c8842881870fdc48380c290fb20cc97a934c8377013c0dd47618172007a377c2fb1cf2031a0a9c04f0c8a1c5c0a98767249118a63b081528b5f1bbc37480268a4f2b9401085270aaf31b43e48cb68a4f073c0e887a30e5514365dc82db18d9131e5f982d518d9072e29c81ca887718a42d787bf006e1bc43a3843a87471e2c4378790853f1d7c26642698e32219210bc7990c5a1cc42ab88b10846085a0fcc7890a19037e0fc829f01be1c043a984c684bf097c13483cc869f0d3c0d68753102e2044293883b10b61c041d1434f88020e2c0a481ad102e2054408883b1096216c1a7472b8e5632d2434c09117cd1f0e3cd91e08e571f0c39591a510d11f0e39587c304421f1c4a78cb6815702ac90848658156236214bc23d052d1f0e3958ae5044221943e148698f8e32da432c3d719362fcc74383ff05aa1fec3e3885d196e10a43f5838b188d1f0e3e183d716fe2fcc20580cd0f8e0b5465b87eb123a1eea3e1c1c116711cae3e1872b18d9206e0408ae68e5708844ca872b1672206c64d8ae51696029c4028811234a2dfc65b8a3d2222311c1cd87d50df603145dc86df10af05dc7d7472b95ca2ce4110881b10ae2dfc65b872b17e5215e64d861f240e16ec32a8ae51696201442388f30ea6187c8e9885710ca308c3208c4690cb2d245ac8b4f080a0e1c177918890af23cc01b839d10ab1d1c3c8472b8aa2204c3958c9a9037070c11040ffa2ba03fa407c08122c1203620381490fc7048c93747dd8a9613323e1c221038a31b2390c7e3118108863908cb504421ec21d1c3a305411ec63e58c6c84431c8411091a50f65115e17084568e0b0b6484542218e0a1ecc0df862d0fa21d4c6d18bf3188e08843e187b1184508866d188cb0c5a481c3e88415073a088401b87d91cb2079c59f8be68fb31054172844a8f671ecc65a47c3984648f459c47b38f8a32da3d8c38705de20144238b9c8e0b073c382872180422b92382c7050e42469465b47218e0a07245728b7f196e105c39082c90f62184c5f9870d0a6614e464d860f017a182457b47b195ca2fcc5dc872d943203342058239102e20ec92f82a08e430fa420b8c4d02ca46145f98c47029207e416990548e1b0334205807f05a62b9a382cae500421f1465a46e3845242a42854633902620543ec884b22dd1846027860f8c5216ba2f7c39303c22caa2f4c9f3241116be3df87610441163620f91a882cf0b1c1b4811100e6059a22bc39d23a110f653886448877079c22b44398a4a1d720cbc68d08c902ae055819715110e963a482a6832f0e940cb87c515050e961d292250c650e9605585e9032e17bc51041a58b5e) (q (ReplayFast.packedGroup 6 0x63c18b83e70c46003422582af0776079423d905103de066c0cf82810a0a170401588dd0f221344260844083df069418b800508ae38f41ce81bf001a0abc22583bb03ca11ec1dc91f11b3611b41fd83e7066a08540f7924312da019445241efa0a211ec0c3818f03de110426093150f1e268c3a98b8f0e0209aa17acbf90f8a2fea135c6310b62136440c88f50f7232ba10ac47b0c4606a428285c711ba268a0f2c62f0a9e14d4048807f208e3c4c79182151e0500360d280051c7a0e740df8dd308ae061c0c7831707ce18bc216847904c200340cd8967063e1dc43b6899b0f221b1c48e823f09aa0c6c4628fe51f2a1102006c00d1c7a061c72c846d04d601b446e92430ee207940d4426b9cb2061c68789a3217a17cc2e38e6b035209ac139833705ea1dfc4634479834a0c5c21682c9000a38f41ce81bf08ae061c0c783e7013a07bc2998479013e09ac0cd833105e24144220807b020a1fcc40884d98c6216c43dd920916f111e623d8623034a00141ce8dd3030e0f9c317847912ce0c7c3c8891d047e054418d828288f306940028457073a06fc71e818f07ce06a42e3925913461dc499d925d262a11062d8807f0f7647b45f641ef88f6188c27b409d800a38f41304005834a001405e877703de027211ac68f0be507be1f38960813b06941f38187000a02f40f78777037e257404e41ef8c92242c0f7409d834a00143bb8609017a061c45d809d046a22ec13085530c92191c9524235917610cc1d141ef8f360f2400189330505027626786231fbe483c9b189330de2242c3a840258aa60f9c2158781004a24ea037c23f003e136404e4005834a0f9c0378c4d037e188c0c3800503de11ec11a823b08261f544ac9259134602143c1925d262a36e428e84ca846b188c0f7847b000a069418b806f037e0f9c62688dd001a343c4d191b508f2490c03282230a6618c42d88bed0e1a22bc5bd42238996131401b846c83df00140d2806f037e0f9c62681870c5e153c29a81ef0476104c071809100fe33a41e691b319d2188c0c3826111a618145bb91b483df00140d2806f07ce313446e81a5037e188c0c383e704c2154c3028581236a120c8f34005834a0f9c0378c4d0c46061c31782350a9e001411d841303de256447e89a2800b188c31782350a9e11ec8d78187034a0c5c11185530c0a242c8da89690252135426b8005123a2404033845b0991088e311862f046a153c23d806f030e069418b83e7044610d41dd85050172068c2a18b8f0056492c220454387ce10d41df862308f646bc04289a30bc247dc26a88ef123a24043f391528a0b1a2c14081510de9088e311862f046a153c23d91af034a0f9c0378c4d037e061c18b842b044602e4282855b0e4a2e3c3b08e6b2496255c48e846d0be623fa282d04b0c5e153c23d925913461e0c98a88ef0b622fb4169919084cf024403f8f131e0608647a34235834a01bc0df8623030e0c5c133823508f613de282894b0a5647243b6896884cf0f9c62686230476104c0f7895922da23f403b8a7e846b188c0c381a5062e0f9c31782350aa6181448589690a5604a424184f684c316c42da8c82846b14d40378091148a066c83d807f1e263b3479882d30ac62fb2037c1a50c5e01bc2a7847b05c2061c18b83e7037e10b421985cb0a86099c11a88dd04c225c22e5c47b0c46154c8da925905c6172a133c47b0c46061c2a1822304c2068c4ac9089010a49644b482e30252177413742238c4611ec8d78187044606a444d8fd5236239ac84490bd0e2a2e3a111c47b0c46171c95b808504ce4962037c22304c20694170818707ce06fc21684330cd2490c241806f00da21c44b8c959211119a611181a3034a10cc216826b04c20b843118187062e0f9c4b787710eda25644b4852b08f619a24b4c6d50e2919a699d809110de2f9a111c223034a0b841f381bf085a10cc11ac187046a154c302896503521dc497185cb875a25a211ac00d130a061c4ae84790352172c4b28771107208d41e69089090619a24b2c78b0f1e1a044b24223834a10cc21682e1030e0c5c1f3896f0ee21db43b1933b04ce088c6ff8037075a06a43c88837215e2f9a4b7c78b0f1e141434086c90d561964111496da48601b44b5c4830b3d252e2e3847b134649644718771046907962e5893503ca08d2493c609017a431457b93430dd6098c4a585f3123a1e3a0f2d1db03ca249a18fc747063e25a673585f292cf188c6e9878b0f1e1d1c18f89651cd6175c013891d09021aac87649658c461e3c2cc925909021b224b1c5c7126a45ac2cc496184760b843ea895f84f61a2c57c45438ee2150a4aec985001a04f2345c2810d1609ea2a1c78b0f1e1a043a886590a86386c4754361a41e0d82133c8c52496099c38a495b886606924acc5d90e4a0f3204ec01f0ec202722acc5590e4a39ac0134957802e019c035859f127717cc41c8e6a924f055c334836e920b02e40068a4491a71c942cc859d090646ca3f8c2ef0242436a28fc4ad09423cc20e5ce870ff621749b841a58396147c56287c915da0b141dc86530ed2069228fcac50f962baa1e7c93b0f921f2c65e41cb8396354c31783cf127e24ea1e7c1cb1aa61f243e58cbd0ef20f2c9a782c518a22e145fc83bd07f60b5450c88d3102230ac42d83d11ca9072e0e589270aa618bc2e1893b0c4a) (ReplayFast.packedGroup 6 0x40431a801d08821c9491281bf046e1412220c1010c6a16e400e8b2f037e17943868ada8203007418b801d088204049128954881b33bc40587f91a2504062208ca3000a110400e88a10d1604045c38bc3081a06fc5a1440d847210343d4c6df197904060808bc2888300743e284410eef328491285b11929112e0d58828888300743bb800505ca1ea420a81bf244a48bc2258389888216c46228c1d07122eda3d4c005003a1ddc91284d30b622b7c0808bb68eef00143e287b511422f0408088af0f6a228429c87c5178206fc6898b41186e1fd23bac38d01d11cc615b91591add1c963928b2e8bcb17949128aac8e4b48946a8433587c60cd237ec737004d1bb63dd8cef17411b5e54b8cef15551a2e1678bc289a30fcc26843038c360c0a1dad281076919f60c3919e86570f6c3f8431b86560c6a10bc189042d199635486648cd310443764369879e480212ac36904a9191e0028892860b188c18246318d1a1f6a301c383117107760ee86d681b3107c06c45c18c3a2b5a206c3df1425007631b801c834b0484937401d90ea00741e583ce803b06941e5801d0f922fea00ec3cb034a1e5c31787c9000a103420d815d15de1dc40e8801d1a1e1702206c40d15d9170652882e70a9e2c0478941a59f164a84663868707ee182c0d287970c4e062431786f926be3d7426a86cf0da604a42f081b3037225643b88d0f234113ae0918c04881b00142e086030c5e24fc3188c610bce31dc3ca840d174e2f6c61c80a9047207449508cc70db61d0c60382ef07b213aa318c62f127e0f3a011c02303a1170600285c10c5e24fc5ea83cf0f922f0c6518bfb18a602a41c58b451762217443e8b428c072f6c1678ba68b97374c3a380268b83294416d8b9083eb159c930401d8c160fdc0c486230ace499c0ed80c7129a135400e404383ea011c02180c68acf00e446a43b5a496196a1c0c00907020ed22acd0a30ace4222002c1a5000a15642bcd2250b622b7a2acc1a5062e15622b3d0a31951156600288a08a871e749d645059b02489456d44f78eea382a26cd093175209f2268c777017a257a252c4110f85020e170823b07ce020a24fc17d1d99028e00480a307031b6c55142678f2e180c0a342378b72366438685e4845f3fbc87380ef1e4506f62a981f3037a02220f9c03f007615e20dec06700d646d20abc47b11c505163b0819b02ae23c2012d25d002a0512002c1a507ce18bc002802504760b8462687fd0391020e136895104f900960d2808307ce099c002862f039200940d283e7045e020c6268005073a0e046a99225062e18bc0c48415037a153c92c81f312b21e1c11b8729088216c46228c1d17da0bbc20283db0242211418744418b622cd20dec189088219140de81b3126908be3b1822e837b188c0de8dff02aa2432220c623217a12040d991c9010900960d283e701060094133c62f000a4e62130cc8d0f8a323a102c3cd12b220e42ce4025800a18bc01281c8828b37ac0b040258c4608140d283e7010631341ce8317031210540a2847b0882154c8da925902aa06cc49d802524964ada0a2c1890c4618bc2a782610aa6242c0a28730840b069404180050c5e08140e4847b073a0f9c626841504cd08161028623010618bc1308553121605140178730828b1e6c4998144840b001431781c9034a0e741f38083189a1054102847b04cf099c3c181f284cf130c265803f22ad081604181a507ce3134828839d0a6a02442528267167a1a1452282050d91099e0d283e701063134828853504cd08be3b68781045d11fe2618193099511e62f983150f1508d63c782350f2111163b6856683e71b1c36292590bb615620c9c03f21a9020e04180051051020e0d283e70312189c20a895b03e6064c041422f8b5e1eb20c9c47b235e064c36286450b5e171c3d6877f12c9064e027878f0f221dc43b685f30e8639ac2ac82e31345020e00281f30106069420a83e712b6189c0c482c90c5e11ec8d78445123a1e7426a8e6b0882154c2e586fd028e4e243a482f3028608bc471853309764de42be89250232027c03f81050fea1fdc3fd8801032606041c687ba888b07cc4ad81a5082a06241f3879108821d242e54441834a0c5c216c5b1214e32b2102c1b3217907ce0d2809112b610540c483e704c2154c48589652712081443783ad0f221d2449d800f03e62f9a19ac3dd16250c7e170823b07ce47bc1364281970205fc0be8ec684ef193c824426b8cb21b22117c1b3039108567e9859e83df062c41141e5a4a217820cfc9590bc104463a28444821b428c91f859e813b005496a4005834a00149128d53198e182c21b92a112721cdc32286e9013a247423f84c911b2167a04ec1a5000a0f9c04e8c4d198e1cdc49c92a11aa63e440df8187021a08ec209831112b20bec31181110b39043604885350c5e153c82889052372129204ec005034a4a84374860b0c8a331c39b8d531f2248943cb8187085a1ea413980c711360434465809d123a11fc48f409d834a00147c89225254209cc0638d53037e0b844ae8433127218bc2a7896e801b01fc006402ba4e608ba006d191093e245c7774005801a1ddc0d280050c1202f41ce83e70056112c70183bb1b36351413d86eb04ee17cc3c5402b800a003433e81a5073a38f46e983e7013a151c493400d800a38f40d2839d08ae))) (q (ReplayFast.packedGroup 6 0x56616181ed03c60752096cb0301ca1d241f2839d025a05649ce82a9074505661f2841f03120bc40ac82a706662f6418d42a98c56162a150c03d1831097e1e083b317b100762d5801c8473000c12f93a6803b00742ab872a803b00741a24217855210b200ec217022a0c5c002801d0816184c21d88a11c9a03342f7881704720b3c41d82a10e0206bc130853b103510ee154801c868b085c011801d05520c5c45842218732313a10bc1150046085c63687cb0aae32d210bc01d0cd20aa43cc82c5077a192411087cb042d088615482210cd20b14329877918721c041fd82b9102e20ec0028ac515422e9c066925284432da43e58b84842f16c46564115979204542ab82f5062e16ac5f94115804621d206bc0d7052103562d586468047035421182c50c5a18bc2068023068a0882011c21700463e2c0df8c0681ab085c06a83691aa6103206ac023042e301c20a818908761e5c1f5840d01aa181c32c85410c56133c2a3847d0bc2162c39882e5079a48bc08a4541842e16d4607443b842e0da661687c518550bce1678b9a841b36ec10642b78e8e195210bc2b7037e0da4342840d0c5a108c1ce886d0fa210ec3b3860f10de24cc6cd8e591f520bcc10b922886d31a1415b83e508460e7468d42b78d0a008c31781d1084618bc3d182a506d2183c15b854108190ade2068747056e085c099857c8a83244c2a042b78c5a133c0c487990c1217841f784230cc60f3432f875d056e032232fc11316fa197c2ae4669879e181c3344685881a0aa42d586470fb20f3a334cf5d079d0a363d181d080471f2c212862f051a30ac3e4802318590a3614685579eba181c206428d884a18bc145c2a5044106b60c281490c6606b4146828b10910da66d1836888871004221451f8cd2147c2ab4669893a129c2548f328c6b3d1c24b8f3c8c230124234460b80ea058a2f3c5e702fa05fc76945e7a05205ec79445bd821648a22b2c5651ff205d4763430f8d66009a185c8310dfd039e8888b8301cd095e2a9857a84971154262418387fa0f4c214885d0306048417788410ff606540c8830b061e16f4129824b04ad179626b81b089fb216c2df8a0a887b0e448bb84e680870fdc30592ad008506ee2cf89350cb6465a0a9c42102a617149a387bf0e1206ea027c04f07ea29c4308843d077213f48fe86fd0f5913f62e386e90b5e1e9c0dd8726863f0fc427e41298eca0bc439d8def24ee2f647304019800e332c34383eb0bfa1e5c20982e104761f541c083110032071418c829502520bec0078df7063d17562a58f768b7314442ca4557a262128c7a34539a0be162487f45358a360b02294c23b083222ca161c1ed05850ce634283388a0b1da451889aa89df0e2c168870f0ee9106e73c8c4902c50c6e18d8241003d103600e840d0f961414277841b0f4616ac65a4505884a1412273c39107a210a220dc40d084a21d2206c01d081a139c277841b0f4614162d5855688370074273841a89df3e2c273c01d09de16ac446440d881a20a427784e7003a16ac636441b8b56106a277c01d094b18bc110c5ab044103a61c68815109603a2231d1a51791106e3d88c6e881b103400e841a88bb169c633441b8b5616c42ab9225194d103600e85ab0f650f1e5a187c516810eae0a6814b16a909360a5838d0499016e1f6818908360e64178927717b20ccc7358d9b0636049c02d435187160d4216bc2d515d5082e1cb820a852f4acc656405b852e016a0dbc3d105ae07840db83ab06150e260f7813c82af08a4285807302c504a6277848d010607fc2d7402fa44a307200ec02f003a4d3c09487c9194504a60178c61005e04a43e2877682530c5c651802f803a04a429c802f269e1794562402f825214e4299802f0c4e062400e853501ca469423d81571cfa22848e485290e220fac0eb859882530074017841f031218bc0948005054a1e5c58191f503a2055466392a107ee1cfc3a1873700b242e435842a587960da2094c01d005e0a9491281bf23ea039400285e70c5e0e24554839d0e863d742e4888302510a96072841f0c4e00140df80c5078e06c4581815b234a18bc37d82a50486153c23d91af123a10b423d890b08ba0c5426492ef0af90a9618b88a1000a17bc05486fb018a3edc2069150846f165c3c3410192160c52017c01d269e18bc0e7802f11624894269402f803a469431781cf0b7200143178101244a00bc6f982590a72179c1c492a10b621b6c11b8c1c805f007408083eb244a1e5c20985b9000a18bc3b8839b245e0a94164802f039219a43e192a1198e1b6c02c85d508c61b3c12c84a50a7208dc2d88c1e894b02a429c862f240a1c82080c5b90a7200142f784a51a26184c3f981010fe9129600285ef0df614e400e862f0ee20e6c28282a51a2616d43fa82610ff623a4677878b0f1e1ca436386c519a62d040c383e9094a090c01345efa37e2f0a2dcc62f0b72073a2f2c7c915d916e6002801d11420fac3cb84130b7220a40c392a1198e3e4402c873f0e6e1ac47ea86ee8b730014555801d11420fac91287970c5e1dc41cd922f054a00bc0e486692542214402c85d50d9e16e42d88ae08b7317bc55e4505a3ca3132220cb470dbe2e1212cc5b1176d040640887fb24121bb200ec01d062e040400e8259244a16c45f6425982020bd211bc0a905b2344c3f282588203) (q (ReplayFast.packedGroup 6 0x11045ba449395fe45445964463829605345ae4331878a000c198440d8202188c8b4927506e246c21e3c2ef024237421c1c27726510bce25f803f25c9034e20680d316a60bcc19ac40d066a30ac2fe838308c630721c1c0d316a6103455e81c116260e0c60b8e8710161fe40538335185617f42e18b9b05b6203c1e344638b660f1e45f8c0e866b10340698b530386301c55e83351802034c5a9840d07ae0ff41c581c116260e0c60b8e870f8e1fec616885d08520b542314383932a103219ac40d0fd630b40698b5303861f1c60342f38386301a07ec61702961f8a069c0fd0706034a07ecabd07062c4c20683c7185a1e6430f808b11e616ec61586b3066a17dc8d2870717920334169807f05e603f460b809f0bf615242678a2715ee1b6c0048372800b0014249432f800a0cba24dc005093511f60028ab288f300145fb444b800a2b0a21dc0050f99107600287ce882b00142db4413800a2faa206c00518490ffe0028bba87d3001429e43df800a2fc21ecc00519390f3e0028acc878f0e0c58983cf183a048c1e388051022089451e91111846050c6008771217a343c1cd8902879f00146128383162648944ca8c2b182e2d2c4028811044a28f48888c23028630043b8889e878f23845ad8c2b182e354c5cd816987be05a21c2c10122d10e0e00283c7184a17fc0e28c070c3618f41c2838318550e161c28c7087070fdc4838c1d0b660e0a1e3c385185a308c1e78c070f8e30ac1fb8907078d0f3e00281c518490e160028c25038a301c1c283f709da10745e48c01157a0d3e1c5814908020b54066834e870b2af40028c25038a301c3f58c010716052461583d708020e14611934f17920b540668e0e870b0e141e3c5a718390e160028c25038a301c3f58c01071630ac1eb83850c86308a1c2c005184a187c2ff863d0f32061c3b48aa70a2e1f5a1c1c54b181d0da663f8c550f8e31f21aecc8d0b52316a192c0e5038d0c4e04b8c1485eb08ec7cd917e85e717d405380fc85af19fc98d42b98f361e7401342a7917e1b1c30784170846478a14dc3d705a20e5414d425984b20982146c5fd0c8909862108f5684b318a49a541018a8604020f1c8eb0ea1078627d907a839b001453041c99e1a439c07b8f9c837f03c47f341a9800a2e9416c8ac2829f08bc07980fb1d6d045616b8ab681bf001457440d58f8e2e1a05dc2d507fe36546a64021800a0082021c0bd064a1bcc136402f8cfa223a011cadf05b62eda002c043039a10ec002804307090016002802f0176010c1b48b5301921c4c01140bb817600be02185b1005d02ee0d5862f01be02ec170823b0faa0724268840c8177010c1b480d5062e1cac08a8a19019a0b4c40b88151076212c05d8afd0086300206fc04306d2053c021836901be0354179872c829f469408a40df80862e6a06ac043157902ee0a780de8087073402183cf01aa0fdc48385b101750356317804303a102ee02181cd18ce1f246574043808602ec2068d53244a0962021c0bb01aa06fc91284d3017603546638729031e010c1cd87bb05722e0c1534043872607840d482fd01aa02ec12380430e0a0b94143828c835315e405d40d58176489406a840d1aa6096206ac0bb244a06a406a82fd02760fac17e824710a207841c982d9160a401a0d4c121025b049459a40d5817648941f582fd152e05cc206923d1aa6181c4048aab0f5e210c39483128177078c0e680bb037e22c205dc1cd017603542f740bb839a0e4c450807f081a078c30483e905fa091c16c81e103520bd41c185330a76098426780bb025a0d7445688bb000104b620984351de604b4456800087070bf40f183e9039a103430482470352078445082d900fe023c1c1885306b90e0e17e81cd081a182412381a903c20e4c450807f10a63bca17ac1ab039a228403f82f505ca033477892451fa1078e0e683c7089622c420a923d1012200409085eb039a228403f8393030218dc2d581430e56191c9b385ef0196078a146c07f1de6159c0438069262a01ac2da9081208642840a4866485172bd45d1427d8a361afa0eac38307b106a692b90cd0351073613e81d50c5e0a3431780c3039909f631781d5051621d40eac1d504fa0c5c25241d5862e0754414446b80ce058a22fd22508af169c56f427d8a06103211ec27d04fe1a4c11e804509f603021c7c3d1071e342a1ecc3d1105d0c4e1ec81e107260c4a21dc005217510b647d88da870b0014603432d89d60a4e0908125163d061669b814f030a0f44149838305de0cb2135c02b04d61d42088c5d70b92044479241d78ba2075a09ac74f02690d160c5852884130624104432d880a18ca18dc6e702750b3e0c48920858717144b141d78b92075a154c11924dd0a9e1ec81e1070a381a152d0630b0e440210bc3ff08062c220f6d0c122f2132200dc5710035078e16c88de835f4b6c35b8e6e803b0cb49924005881a155c17e801d000a46941e74005800a075418b8e3d042d00160028828825b22ec15981ae800b04b417e801d081a115c31780051a6a107c0c4823b07da367c22b86690f3218b406486e115620d5437881e7006e15747d48501050504b620682fd003a11ac31781e303da0bf400e812d0cd107b6300874d0312154c152845f1216150c1ce847883c7103417e801d08d6085a0eac5ab111d04d609a81eb179d) (ReplayFast.packedGroup 6 0x2cb41c883d1017646720c2c2a3030a328a151c2191936078c596818701be0f643cc84210ed632841eb82610ea61fac0e08c4316ea0e2c3d2881f08860bb406982db22e2140a10cc1850432328a106c34f1885061610681e3165a4d7c0c2421987b2078c59681c116ea037c3f5934f18860d3c5f4420d992a0f640f18b2d0bfe22fc2d98c7a83c70f640c781e30c3608346508569020632542d9854b18f5040e3f085fd0aa6040a106c18f084a071c0f183cb0305078e1ec8c9b0b4e32542d6883f18f506de8d28be8835b0f5429341858f8e32820c1c7c7194504b61fe8d1e81d304b406940df81be060c22b40df81d22a7c57280df07962bb206fc18501be2b940d68aeb0bfa246c0c18adf01be03a454f81c1152e17c40e18ac5080606b457587e101a632ec2cd418581be03a454f81c3158a060c56f81c1152e4a543fd885d07aa2b940d68aeb02ba2afc1c583fd0fc20f2c21480d315da295c17787950e520a8c0c24183830606b42e18aea8307037c0748a9f035a2bac0e08a9703862b140c18aed0fc2034c090839116361b6c55583d3080632ec214885d106621040db418381be06b457585fd01d22a7c31083490846168418f8ac503822aac0698a970722083455f8183234a2a820d6c0df01d22a7c31081ad158a1f1c57684230f7e1d4c1e58ae50fd62afc0a683fd07ae46942778ab4835b03a42a08a9e830b49a455540e981d2037c0d58aeb0f2606b457281e3158a1f1c57687eb157e207c0c2875304c22ad20f1c1ad15ca185c07480df03c62bb447987530bd21fac55f41e3835a2b940d58aeb01d2103c0f18915152d078e0e280de835b037c0d68ac50a8e078c55f8149080e06b456281ab15d603a406f85f702421b9493787530c3223cc57641e3835a2b1406f861b03562bac07482fd08221de45768619081e1dc41cd81c50f1e1e2c54b8681024249bc0a1927503c507562a9855b027906b60d58aeb035a2afc3e38218835b03a41c8840103562bac1ee879305de1f1c576934f156a06b40ea42198ef22bb20d5c1ab0432071c06f935f15be17f445f85b3159d0a6e20c850c8433086422f8ae48433037c2a380df0c36022c57686190bfa4ccc074922515be15a45de8805102228f49048143157e1f7c1cd877110e204ce3c784b5014103a6069833703562afc0748165026503a614d8aed01d206ac10c81c6853703a42058ac4843303a456280df0fc22bac9a7853d156a204442d829a8267037c3f08aeb01d22b141eb81ab15ca42b40a58813102a21fc42581c723c60cdc55f838b0552110c3e38d5d02661d24576809f0afa4cbc22384fb1fc214cc56c878709d21d4c3d08351043241e219bc0e90a022b12154cadf0b4e2b92074c2a901d22bb42078619073a037c23083370a8f071454b433781be1f84575926f0232048c56f8749066e15f43c5879109561a4425f87ee88c305240a58abf08c22b92154c143035603a4576840f0c32037c3f08aeb0a8e2b940b285a715be07141d282a9152d151e0748aed147a204c3fd840f0c32037c3f08aeb038a2a5c9378b9702322b7c2a1c74924f114061068aed0817037c3e387e115d508363f580de81d3150454f80df038a2a5c0458aeb07ca469455a840b01d22afc3bc82f1072e2b9430b814b24de046410640e98a822a7c06f88f30ea6052407485008a83070c06f453d9a6e2b9406f85ff117e38f456785b315bd14ee6e989ab0ed21e3c3c586810ca9140669b831715c913f616a8bed17f22f4c3a58b0689db4bc4251849921e50ffe8d38499095a440a1a0cc2912a500463f0801080372ee400d8b4709da0ffc2808ba706820ffc0e083ff0a022e9c06987eb1786100c3108aff0f8e2f04555856907fe0b7427e859a8a03070c1ff44ed80362d1c1ff850107fe006c5a384ed03862e9a276c4ed0ff621745d083fd07aa347c55544ed97420ff41ea83ff00362d1c5dc84ed17821f84069853b029a0e2c0908a5b04ca06444268aab01ea200c0c044ed91c213b4294c12101a513b64708119177214a45da8123176e1d2469784ec8a771d4c3aa8ab1178514a60c78b4b0dad006e5dc83ff0a062bfc00d8ba703be034c29d8ba10a522aaa29dc3ff06831f841a08bc08a530f541ff8d3710261fec41e89951769006e1ff850303be034c1f2839d0a520fec2078407081610d45e18ba100362e42294c3ff0a06077c06987e117820e745dc814b15fe185c0d5926f01fa04645db83a50e92059419b8791218612aa281c3ff0a0607145d3450397722aac1ff852917861fac5d0834f0a0514a629485a7176d14a69af87c71781140e8d28b908a03070457f43418fd62e320efcaff06822edc5de88051022077c5dc873d044a2e843f58bc283bf0f6c5de880503be050c0a48ba10ee224d42d988bf1759077e4088a3d17861fac9a78ba117220bbc1c392090b7e077a1a0caff02420bf42fc83411772154c2808bc3081e1864281926f02062f02281c1430292227c3b88ba08a03154c30d85f90ed226ac1628aa70fae1ad41de857b0daa0c521a0c5f915fe0d045e187eb265e2e84203924f09fb16b42fa8bad0a9a2ed21a0c14b0c2e06ac57f8121081e49bc1a08bc089db16b45d644eb820215ea0eac14903aa13f430144d3820a45740c844cf9eea05f47d744ab895605fc0be8ec0894b2f0c3d48ca28883))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc2a581c3076219ac0c487710be600dc0f4907b04de09e41cf804c83d300d41db81d702de17cc01b801d0ee208d408681cd03820fb41fa815d0a96070c33582e902e70d040f4813b02e62b0432e8a231ed105ce09d8263055205cc2d982a2846b00d41db81d702de0ecc3138b0301ca47d4163859311f9057601a83b703ae05bc00e8dd7021a07340e08035003a0fb409d8235076e075c0b7854b03860ecc1d8866b0c4e06240ae823f0ee21e4401b85f309aa1b6429880fd0366091417d825f90f63fe40bb901e848b04ec32e8825187a0e2c80f423f839a00d400e83ed076e075c0b781c30ee20e7a0f4c2fb1049057601a83b703ae05bc3c0815c82df073431d8189063e167a0aec10d046a00d400e83ed039a075c31391af0ea21a040f4854b00160ec43c7903d247e21a2026c00b02de097c140401d846a07340eb854b0382070c0868035076619ac31380c507f208fc0ae81b3171e00741978aa105ce15640268091050101361908091009a47348c8401d806a0edc0e681d703120ecc0e081c307f2152c086801d0dee0e8a11fc035076607340eb81c103860fe42a5810d076e06245818aa105ce0b4400e86f706a108d60e681d70a9607040e1810d006a0ecc1d8818907e20c4409d823516062a8417382d0846b00d41db81d707e206240e6863b0386189c0ae81b30a620c1426a85f30e7e217c0f5c39f0f21075e29581b3198506c68e2828b014a2c720adc32d05262c2a09acaa109d904360e680b30bf2062408040b3a532012493c4035839a189c0c482e3006a46bc0868531171e4adc26b84d5010a07040d88027016604d427540b385c60f240e68189006a043495b80b3060a189c8d78b8f010a14c426a8027006e135c0d881d70382070c2a5815b02ba0f04335823f03d608d412242cf96422d0c3e38b4081d3034c09080e884c7098c81684a120650a868e2872e84c7125c2459030848b073431391af004e00dc2a5815d1f1a0e7c4344235873e08d20f5c1eb126108fe01b83c125d20124023813b02b2172c5ec86930df6098c427823b066d04360d9803481c317e40a340b3816600d666181cd0192070457180e101b62c0c0e182e3079219ac0c4863b0a9614540a3859f059e043411f82450eda00d2122c2e3039a19ac0e18b0315c6036c07081c1019218ec2a583c90a2a06240a382cf021a08fc1e082e90b3e189c4a680c90312091461486f50d0e19fc150835d07fe00ec18c8171204a125c8104319a0c2125c83242a1904a0564150877105f7037c13884fd01a509c62d98c66848b05bc1228565104a09c4356803706e509c6138907b02b109c61a0825f82b22092122c139128905be96a8918821b167c1e082e71542091432886d308ca465c3ef8319021a05bc3bf809113a505be06283c104be04ec2b282fb063a16cc1b48f791f3a05bc1384369a38a0a8c64b87c719310c6655082e70b3e1f7c3c08783021a0c6418e8565008e464218ec0c5054200ec1b4865d05f647147b44319818a0ffc15482a100760bec8e280ba85f723440b9902685c7189c17185d90bba14c40d9908885c706241e6862705c606cc661859f23e61c8c18c877105f50c6617181b3039a330c0c483cd0b3e152c31391b501ca03840e1866b1a82043418c835101224b3c2cf844505d2159418e85e315410d463c884450b3d0d261a4904302ea3bca1a4c17702fe3b6219dc33b20d605d4790433b82ee05fc771431d8f224b3c04882e902b220942b2431986320c743bf886885c707340e18189079a19ac3138aef0a6214ac5c78ae3256e135c26a92db0a9605540ad801f05c61c8c19785590eda009c2e581eb006e1e44967809105d20e1419d804506822a848c8433b85d2056419bc82523210cbe5718aef0c4e23f4163431f83660c12180c3f306010b46048856485533e942508f9e8547317c0538b1e84e33db4245849d1ede146c7b8424d865e112c168847c8453160414142198c3615a20dbc16516ae12aa028c051210a06da106c20d0952129c2488f3e841b18d42568499227906de24a9360834b19d488e4185875e3a2a091d113223e13847d740d581aa2e1207ec271125502ee1ec81850fc2328405d8c61073a048c64d81a516ea052c0c18ca3081e18540e28b2d01fa49bc64a81190e920e942be879102ca32fc2554123817631841ec91990306328c0918c43081206dc65083d9030a02ec630861902920714596880d24de325408c8542824706dc65081850306328c05d8c6107b20e5c0e18b75081e18640e28771165a08a43c581430e9249bc0918c94836f0f643f08184834b0f6405d81c318c1061605d8c6107b206140a181c316ea052c0a48c9b1886069465081338bfa4ccc30d839b0ee221c42b481330fbd06961ec8185017631840a181c316ea052c64d861b0292310c3cf839b0ee21e3c44f89350b3a09743c586810bb641ba0c2c0d30306328c05d8c6107b2070c0e28b75165a103c30c8a3d07b606944098ca10ff648e49128c94830702ec63083d903860f6405d8c61038a2cb44798753011632845ba818301a62bc440288470c821fac6214183836e2dd41ec80bb18c223cc20b8287073a0c5c3f5833b1936310c8c2824c817702ec06983d90fc232840c1818517d2078c59680df07b207043f5820d16e902ee06f818517d2086464d83d903c6) (ReplayFast.packedGroup 6 0x98e0bb84aa84bf49644d187710366384a0d1c1a30189096e355886707ea16bc38e87ae84b33b1c76680f31d6108c616e82308493154c96d85e0848f3f0c0b88fca84630b4c5ed420d8956078e0b881751d91076e0ed817102f63b920edcfff02ea3b320e5c51f099a00820ddc4e3191506de7a985191e8106b6035851101c212120d5c2771b7106a61428c40832303ec07a8fac82d3132c10680208267048c7d584df1f5904b60ac8020821b112401040e7862e24fa010c0e718b600840e1810d025a04cc0b492250322253a0b4c133244a0084099812d021a0644593825916b605a412d8d5317562ef45c94133825a04340108191164e04cc60881a9169609220d4c12d157104ce0868191164e2bc40108cf70bea04ca096c12d0fc20082096c12d021a06445938c8d172e320a096c191164e0434096811911c21d340108ad116b604ce4ca8c7c825b00842fc8749073a0e948b48091036d0436010810d0266070c5a680210fc204b2099c021025a17f47ae8021025a022c08688051022304c51e822502663032096c021021a2014408812d037606a40108805102204b40dd81c303560e741d141ab8e9206aa096c12d035906a60e18b4c825b2014408872b062e04b461e9111191d04b61cd87710f1e1e2c340812d103a142a096c771062e008408688051022304c51e8143113e06a2086c80510220084086812d035a1cac0ddcd37044a06ea0d6c1ad004106ee61e87eb191d04b60868021038648940968b6d0357169c5b5412d8042022c0968c8e821b043461e8021035606b60e18b6e835720244218191164e0f6c1e3838702420bbc4008805108e0524203834b04220602086c021132a0e6c3b8878f0f161a0420882fd103a1dc43c7878b0d020ddc27b83c3021a17e4080410d8322039c08687508353186c1cd87710b3a097449a85db02a506566fb8e268323060c0738c5a830707140e6416f8aa61602073c16f032a2c9c1ea81910042039c3f58bcd187a10944128acf0396060a0cac19501ce06b4010419583222f82073c0e7191d064607391a5191d039e07384250f6a0d72073c02101ce05be4ca802082a71e2c1b0878e81cf054c3da81c116de039c0d54153884a06a40c881c6821b064459387e10cba04ec0868c5718162dac63c800701160f6c2fa8729190e06540b7840f100a30f49278811245e06ec17081da821b2c9c0868153038e2ef440288110116169c64781bb83762dbc2a88a3d02662f7a0ddc08b15a62a6457281331479054e3f080d2821b1f843cf81531806006408680c5048e02441184153964e17c42fe8bbd100a20440ed926906a60fd414687170032054c3948b6318ba05bc2d388c1147a30f462c80cb02861dbc0ff81bb2305076e3f08c5b1996001c02c873f021a031496286c903b506460e18c5b19062c9c0f185ed0fc20cd41c881c30322323c201859b22fa2094934834d0411096e6048bbd18f106a63f081a901a509264ca8c088353316c9af81910206323c59392710806006c06f917d035104b63f0812d081e1864124807f04b63164601814b07260f842d3812118ae4d7c593425b80fe1f8491282591912052c1f083930b4e302a12cc1c50cb909260968ae5158248942d38ac8825b07340968b2707aa0e542128249098d04b61ca84250f6a131c09683d1049345ec221412d8f8e091c2078acb1022216c3e380e71822092461e8289074204b2124c7c70e06169c642424795a21f8455c42458b8e437a11fc61b068506e62328c29037108d678585891db508ae75785891d3d02968e28b29014a2eba10cc393071a2ff2105cf610b0e3d620f4c5452429076e0488e9d1ee608ac7b341d79ff23ffc8008ffd09363ef20e8c4e509c640ba086c10d12790496950928d20260742073c7e10f2e10042128c8f066a1864306818707ee331c9af87290e7e1cdc64185a7024a131c0738219187a14cc0eb8825110a2f820ebc77107220f44200829522f601fc21e8ae707c20bb40658143053506b60e087eb187a2dbc1a780de83232c9c13a8191009e15240d687eb187a10143f0838b03ae2e4c1248c0883af17f43f58c3d03ae1ebc1d78f57058a1d4c644801b059a09920ebc7290e8205bc52b85f518f106b60458c5a8323022c0c891a517ad06463f0808b0bfa1fac59381c7234a16845e28aaf03222e2a099c143029204cc61e419182420f4416d80a5032206b440583a9179a075c41a825b04b21b6c0dcc73f202506be8db81b90d7a1aec0d741d787fa100c61f41b9a18206e2010c021079d06e61b181b900e63e8c7c69249259506e60e6917903ae132c0dc836302ca076c31085690e55076e0b286210ad24ac40e185a7190e32143e38c5683af0d8c14241b9a2f20d8c2438a3f0419021e043809100d6130a06bc2f10822035a0dac3e5041506a605281ac82e70b740d4416f9c5e0caa0aec2b90d61043612382a10e5e029459140db9ef605d4752404d809a05ec0b88e9e809b3d940ba8e9c806b02cc448401d803a00d40da88bc806b06e400ec01d006a036c0ed811f0ab6422201ac01d0c4e1794298401d806a0edc1d983b1039a19ac3138189021a070c0e081d70a9605bc0ae8235003a0fb41fa813b0ee2013432884d50db214c407e8279036605cc3c1825f04e22092026c10d039a070401a801d07da04ec11a83b703ae)) (q (ReplayFast.packedGroup 6 0x6b403c8001097e12cc84a90910d3600cc04d833d000a018482081af06ce41fc84e806305e621dc44c889d05f635542af87190326426a030c005007200042599091097e425434d81ad011e0aec0b88879200e22dc3af909b0cde0c72002c0650072000426d84b3212212fc84a81ad011e410403080048137000401f809b200e05c439a409b800200fc01c84b30e6636bc04d810f00ce18fc8d886ff248e189c08f860508b615cc4948248821f026c01c80010966424425f90950d3601e40d6808f20820aec43b889905f6157c41b409b806600e400084b3212212fc84a869b035a023c194909b0cde019482082bb10f222dc18e4065800200fc98a4033807200042599091097e425434d8079211a05dc0be9041200e043c033810b10ee226417d855f245200cc8d8805d83820732019d08d006605f480381772082042c0008039097e425403c84b321221a6c087887711320bec2af9229033a00fc92381ad011e0bc4199875f09b60012019c17d200e05dc820810b000200e425f909500f212cc848869b021e21dc44c82fb0abe48a40ce803f00ce007c3998daf00c6017483f8fd10366026c1b791b08003423c03c803900663e1403290910002043c43b889905f6157c2b19007033634ca087c07905de00e2000c039035a00cc7c28065212247dc0a08ac70001019603592d88067423c03c81ad011e00e401984e1034e3f44032810f0ac64bbc803410f821e0bea0d3c1ad011e138404f80790072032c99181a7000211ec84841a780ba0d04176410fa31a0c2a03cc289035a043c84681a7208206bc83f85830002087403c90910d460d2a144c1a7208200e4087908d035a160c00084b321220b2c95d4079835a023c01c908f05123e1410e9091097201e484a4289835a160c2878000834f00e42c3909109724254259908f021e42349ae885920fe1a740d68583011e0004032807925b23e12087c1ad0b060004032808f00721ccc6d7821d212212e42598525212a423c84c867102fa1a5c03c831d200e3e1445a803b012e222c00f810f0a420b8c0d384db182908762c39041035a160c7ec8000835b00e42609095035a423410e907f02fa4c4c80341ad8512401c01c84b721220d0c18f8039096e424414481ad200d0c7e2c18587063d0a2601c84c1212a12dc84884bd211e158c431886b11320a2417d4343807212f484784b72122130484a82cb0686401c2b1886310d60d3644c82fa868700e425b9091059606b626090950d3612f4847803b261641fc03182f310ee226417d855f0ac206b218fc63f20810a262c1858705120b2e2c28587069a4272144c285208106b684d8329106d00e60e6803921220adc84a82a1211e32fc14486010552023c27880530e6636bc10181ad04bd080e30d8bb2835b00e484882a1211e00fc18f834280731ccc6d78351011e07342a481ad211e0b7c84a86af0d920d4404785111b5e07343998549035a423c16f9095207e038433f8681212e426c2b0926100723e1413f84e525662b5464b82cb014906b601f84690406193c0d643518e6636bc137829b211e14bc84a431f8b060c7a1a7c24503e10d361b390408697149484c4343a42a41021a0d2210631050635086a92132050483f432186be4b3a0d2c6610b0e06920e2c32103890ce60e58049037d0cde27084e51e910cd626f8ea6810f021c0e5433188f608ba197d2450b810c3e38d830e865b0fd42d78d2686573ed42c38f7e809717e402543279ef2161c7d043218b0e161483e431f8b0e4d741be9090863b121c3614319890e4d8218bc48708a10c2e243844c85fb121c22742fb890e1052179c48708ed0bbe243847085db121c23942e3890e0fa2010c4a300410b7e250802085a714dc01042d189520082166c5ad00410b162d280208587126401042b7892e0082154c49100410a862458020853f12b4010429b894e0082094c3990251096e12d82d6852b0e549ad40d7872e035a028c49500a109963548264852741ec1a04103a6be040a0f1c17703c50a2e1db833085131a0c17942798fc20732138c2b90db90996031845303f5074681b81d11ee10686341861082b3151437f4135898e489439540e7937e3f22061c2710186039c13885ff026a22fc010413581ce189413885ff0c7a0b141de83cb13561fac09a87690f32121c28281a104ca1464206925d0c620d8490a815884e30f2c18b81c684df1274010426581ce1fac09a83170ed20e7c3c54135826a0732131cd751b9504d629d876904c624bc153802113561aac16283bb07964d3c3f58625062e099417486c905be0b0c34191650c7a141428c8e130269098e3b482c507720ebc4d58dd304c60a9c35586c90e8e0ce2132c3270f0e0a9c4164263856e1e1a12fc4c726661caa12bc763122108be2a588e3117d07168a590770b3e162426380070e5504de09b90c7038a26542a5829e838b1e441cd839d04ad04de09b877f038a08bc3b8825f0386151212fc83f0f8108be0e2822f0386059433385f90ffe12ec29f4137826e0e6c1ce878504af0714117c13b061617e412b41378386265409b878b0ebe431c2ea41378a8a042c0b281c50dc604da111c61b068e11ec45f854b11c6171c12f89a324b21dc492e8222841b16cc0104081810200820dfc2630419053e0a7822f037e3c320e4c0f31d6506460e481911a55) (q (ReplayFast.packedGroup 6 0x45608a82d517f103de07b80de837709040dd424985a20aa41378f2e84830b441378f3882830e6c0e18749074a050437187910ede0eb441f86c8803b147428d801c84670944750414f91ce053a07ec2830d0e03f2116c12706fd089e67682ff0eb508661ca8218843b13c402485731aad086e00a8df702c5081e42b8f8083db145c6bc40d987660ebc15f851d01b106ee0dd9134839f073c79882c3224d073e01082a11e7907261298ea2837700847a541af87a2110a0d6c3d70886069e1c880d2833b44b41618f36831f063c15b829f1e81064630d889511fa07c20c7cf4f0586450a0c6c18d1e6a0b7c7a7418d80420a7c89b413382663d041508f3482670084161912a8247048c0dd813282e70f541e98afe82db171c9c491e282d71dc4326414f85224324285414187321d24841411f847610648b9838881ff1494864875c81eb0b0c1508f0e81b30ebc96b40b38a120b1a057c41904764872020c61b2335007e164823101b2007c1648231008208ec3fe809ba3c622fa016c19b037d007e1648091013602bc040802d01ea007c0c88f2320f609bc78f401f81660b4c00f40b381ea02bc16e820d18bd007e059839f04f203d4048802d003e032c057808105ba08346348b1f05460f8c07f883c81670b7404880af005a02cc1cf81c101ea0fbc440808102823cc408f82d31dc230cc0a48b6482830244057802d01660e7c0e080f50102250407b811f1dca05245b2810d16f1047e2ff822d02d503de16980ba81eb03d4059c173049a08ec16480b281eb00b416687ff098d00b605780f701ea00b41cf801317121d242fc82c90a86154c71e853f006a068419190e5047a0102016c20d005903de07a80af0c76083416680f7098d043e3c8916903424a6207bc2c9014600b408083a281eb153c057c2c9015e093406cc173047602ce3fe81ce815f152402082310476026c04882c9015e1ff40e340af89a202f40c8409b884e089a00fc041003e08c411d809b23c607340578099045a0592057c23100820b24522801f0476026c0e3819b02e2096204dc2c90ff902660e48ee4803f0b2403d817f029e03bc07d8d4b148a05b4040817b02ea3f147e6819b2526007c00a80750495024e062823b1199023e7f885871f9901f67a882df1e7501e61618fb280cb01940778065058603d47b0406580c203ac75d82a11d71018675382a11d51015e15b82a12271010616e82d9174d00e67a282a11e7500b616e8c66800b000400286af005a00e428d805711ca239c6bc800b0a320b040308eb51e323bf476e8299008201941ef87830b123c72032c5f900c70b3412f40419d6a3c6477e82990582355c0208f0f058a04341ef8b7317c90186472800b11ce00840308d5704224342030c02111ca002c3578d790f06073428c851b16e617e4291853904bd015e00280390a3600b400084830a221464030802100ae1e140e6929916e602cc9ab40578a32146c2c181d30f061e140e68b73239a43ec87c90ff21fa1b343db867700ad018603180611e1e3f848e68a270399018e78c8eb519b2335c311826701c2018c1608efd053211e43c2820680c745e4427927480c33c5c78c86cd0cee160c0e987851e361584020884f1e3a1edc02bc69f04d1010678c8eb505823bf414c84130f0a404c1038bee807300e4341800500822394005846900a326540e64041807207343ff861b26ee473201cc03905a209bc78740399e26008487a402d82120012009c2cd098d0016009802d05860a8478780050d2a1e0c78e8585006707343eb8134805b004c16182a11e1e1a0c00081d31e2e19dc3c187851e3a3c6c2c286a50e32229c78c86cd0f6e2192009c0051e221e0c01090f300260634024817b2041004e885802121e61a0c00081d3220a19dc3c291090e321e8445391070d3e1b343db80ab11f210ea002c0051e260b0c880400585520b44788400180023bc40028175208100160008ef102f605fc803908d000a004c0194005805a424400290950b0a00e2009c02d2122001484a917920fe1aa40008ef100ae004c847802105e621cc43b91951132336c17d909b0abe0ca444d403380023bc40169091000a42548bc907f0d52015c009908f004201048ea8583006501060169091000a42548bc907f0d52000477880570026423c01082cb00670bcc439919519b61e1484d402d80023bc4009908f0042001484a87331b5e01d425a808f02f605fc803908d003e3e1427080f70059007e08580410c96007c04c92cf06424a1a016c0011de2004c8478021000a425425a817f211a06bc83f817b200e023c03a802d0066475419e83670632427444488870d4e465446b830b05fa169c976403380023bc4009908f0042001484a84b51eed004e00290950d0600047788013006612c4848817b02fe401c846804908da157c3c1909d115616141a68876806700040198ef08027001484a80011de2004c019c2c3119e4242009c4db000a42540008ef1096212ec22c84552122023c019907f04361aa4846801300731e0c84e401380023bc4455817b00fe01f4439900700a21fa42de92931fa2063c7c28013012602ba019c0011de205fc84681af0a9a0732002c00500023bc414f86c1232208cc0f6908c800b000477886c102f605fc803908d0092042c8c8807306c62a949738fa3003e090406c40018072) (ReplayFast.packedGroup 6 0xa0a02fc1cd051a017c013806f02621dec3c5405f8cfe1a1c3c64049839a0f1400182b906f200dc02f87dd07e61a24024828280bf0ae401b879d11ce00c40468790808f07340e08011002e49342ff83f32572060c263800f0476061c023861d112a239c20c87c3125a152c05f92c7049609ec141915b055a4294296811f0da2247419c4047834a1aec94e836b1c4a161c6c94017839a011c0c1800f03fa08641cf820100d201cc03b80170022131c1f981c1030e02d402481a5013e1df4971879b238d011e0e68183001e07f41cf806900e60fcc0e0804924f500460e6800f03060fcc0e085ff002249ec180930b008e07f4039839f0091011e0e68761028a156c0c84011839a003c008800b00ee01cc0ea81f08023073402f800f04761d8404f82ad008e04f405b80110451011e0e6818703820fcc0c1800f00be1d8404f82ab0c36021c11d8131008e0a0c05091c7062217643cd81910b3a16643bd836301661e32050c1cd04760a0c30d808722b60ab41e2893705f2095403881ff065a1dec12e878d03ee028204fc3f304760944098831a810f1aec3b8929c80bf003c00b855b0216017c94e8771039a186c2ce405f839a186c35d86bd0b45012696381be8077152c0e6400f839a0124057861b010e017c01d800f03060fcc0e085ff030e18f405e925d013e4da44a18549070a22fc28a851b0ab6054c233894d010a00c401b82b8813f073400781c107e6060c01d805f010e02bc02485ff0c3618f405e925d01be08ec10c807f19ba027c96391b1248e0dc405c8228813f073402f8183001e034410c8087015e030c0e083f30bfe186c31e80df00fe33741648049017a050c299823b24f6027c08287f30ff220444308a3d01fa0b1c1fd80d3071e31da07ec1cd0c360fcc11d85ff030e0ac4289819e81a3073400781c107e6060c01d805f010e02bc02485ff0c3618f405e925d01be08ec16082bd077e034400f828081a307340c183f303824b1c0ea917f020e0bd205ec583037e4b1c0df80df04760a1c10c80ab06920a0c03f80bd17ce3bfc0a4826509120cea024c1cd015e030c01d81830382012205cc0af010e003c1f9823b030e1db43b192e312660f340558184815f07340e0800f02ca060c043805f00760fcc0c381bf016a131c057814d02960eac5af87c716c102be0b280af037e0864055905704220d2205ac1cd04c24b8c14e40af84323b7a043c00f03060e7a021c5190a6900ee0e68183001e0a3401d86b90d5e0e7c3c7403b839a0a3432b804326be10dc2ff87170f2e003c0c181c100be00c435586ad123a00ec0b2861b25b625349b485308077167c009400f839a060c1f9823b0bfe061c20c800f00860c441a2935f051a10dc01d85670602011c18d8087058e1aac35a8030810f0734146876f24d20d1415988bf010e0d642848481015e0e4c1ca820d180902be10692d30499021e0e6861d0ede0dec2b4878504f900ee0e6800f051a010c9af843725420d1420c83f304760044465927b04e60afc8e180af0d5600c2007c1cd001e0fcc93d80b50bfe0c0401d814502be1dc44b5405f81221ce40e6404981aa2da201dc1cd030617fc26388bf059900c6264812c801f07340c3823b08320fcc3e181c10bfe00c4007800b026202e4023803b00920a0c3bd805f01a2021c2ae80fd02571e1c3b7826881fb07342ff81870f0619fc1bf83c501fa04ac31c810703c904ae0e6863d098a1744283838281fb073445f8108810f1dc42cf87870d5e021a068c1cd0a8a0d9c1ac83cd0bb201043c380b38cfe10c2043c1cd0baa4ca202fc1cd117e0e8a018c41907e6061c0188253039a00c411d83f30bfe04ac055808701660a0c02f88bf265102f606f807f1dbe083c76d40b3839a060c0e092c6810f073401880ab030607043c787910ede15d42b78315010e4b1c0e6818704760fcc2ff82830c721bac2c040ab8ce642bc3c8405f839a10643b7837b0f161e3c2b786ab0d5e01040594031839a08ec1f98419030e03f41e68359023e0d6c0fc80bd0f860cf40c181c10bfe0a1c963805f0062173c31c85770f0a021a02fc82b0ce61e1a018c1cd2562227c263855f07e617fc0c382830b0215bc3c38383098212d412d891d00be03440e282350d96099c33d81d303f608444139195015608ac38c8031062e3cea07ec1cd03f202f420c818307e608ec0e085ff030e17641e28003045a15dc96380fd04a108b63ce83c5106e226c923822d06fe193c01b877104d3080c242812c840722fc0e641f9839a02f40c183f3047607043c4820308da1a240fc4203839a15b405e81870bfe080c30e858084cf1a8c35386a9229108d606f807f0469080e0e6823b07e61e240c181c103f34b1c14140bd839a061c11d841907e61f0c0c180bd03f20a0c499876f04d2099c27c845509ea0a241018012851307342e992b084d3047c92383c5074d099e05e8266820f07342ff818709e6041a0fcc1cd017a0fcc2ff8187000620ac3c481f9256a047a133d1c10399094e08f9247078a0dd2128c23b23de45fa114c1cd07e617fc0c3861b03aa243c114424d9de63bfc7908f2d0d323c7a07ac24d01ea43ca126c0f500423c42125c7890ce6072a07dc8e500164d5a078c29f220501ee03d81db01f61592077c24b01de03c4811424b9f8a03ec7e0409981323b72120d2e11521)))) (q (q (ReplayFast.packedGroup 6 0x6ba0c6c03b039505ee343830e80eb01d40b44175895e36f20a4c09102d103d613c813a80cb01cc0b24025839a3f4c26d81cd031a05ec03983e70faa10d41dd841109b2042c07a802502ea09ec03280a72346237457987bb160e05241478eda804b027c96180250a621fb40df418d836e136c96e8533059205d423a8fe110de02bc085800f031a1edc1208cbc836f136c053886f001e07340c68611239a4d5c0df8073017a15120c6d2dd02161edc5a1417b89b603148e281759d4a01840be86111d39051e16a8bfa82373f840d080b2821333b416f8ce081e7004408480f481db027c2f040eb9eda137c7ba40e787fa4dc2047ca4501ce12cc047832b01e6082a047c0eb01f2023a073ca4509660a9419380ed01cd041e271833481f71dc40a940cf88c6311c0a48b7e80b319fc1c186c901560162052c83102ca01743e040899d9e0adc765407d893e3c8a02bcee105be3b9a029c2e715420042024c049053e0084722404999d60b7c66f403f85d619b4174400b8c16059417b9216800b0014161803e800b00fc002800b05a244fa01fc00500163d041548f4880174b4c037800b000a063c0998f41239a1e0c04680cf017a161412f400b9e4e00140c7813319e202b40be8ed1009208740d040058016111c0c686af00a6144428c805725a602b403e8cf103da3ba404f85e108de06dc0058447007e08340bb82cd1e4e097c3c18553000a1edc657407d813e35f48fe80370619015e02f80538016014c1378f4880a70084005403f802e01bc93f400b80a200fc0058e7f1c961a0c218400b815a015c288800b00a601f407091cd03e21e1a03ed09300f9002e02b800b015a02040ba82cd20e60804572405780ae002c168913280af002c01f80ad00ae029407091cd0111029607d808985a2453203ec8e701f6084a02bc5c903ed002e01f80ad1e6a3d3c678868300a21194234808d00162394050807d028d00fe05692d31e6a33c414d8f49007e3d540378053832e027c288856a807f0a6c7a4806f05363d2467886c1015a424c01f808d1622084a01fd0931df20a6c7a48cf10d8202b40f0846723ae1194756800b1da2193c184821301be02ec06990b3020e4712007c2cd014a003c08d8053228a0aa402b803f229d014e15b82df053644bc8a0803f807e014c04480670b3e1cac016825e8237046c7a282b71ea1046e161829f228901f62888068801f0294166809103fe05ec03e800f0e56131c0038073015e3f7c08d8ed70a8a05c4776400f82f60244007820e82f7029414f817b004240ec89c8fdf0f0d083e05281ff19fa33ec107808d0a2e045a107ccfb014a01f467e81ff08ca475c3278ed702e2083c776400f814a024400741ff83fe453c14f8f4c83ff0a6c1688f50814b02940ff801703ed07fe03780a5812200ce96981ff00661abc79d82cd041a09bc7a6800523ba2b94447872b098e00541f58eaf120e04b4052400581be00cc10a8eed02ee3cb408b81711dae1bdc85f851b1d7e083435782190336060c75780eb000a04246938896843342fc09d8139073a3abc9948d270149085667d8cfd0d5e083e02f81ec8403017c28b41ff80664d5c34191cd0342002c218808d11ca045c0ff817b05a2361c28b903883ff023467d838480670b3404881ff058600e401991cc83ff3d140bd8021206a068489741fd811a005c83d41fb80be17820fcc17f058605ec0ba829f222e40cc973907481e307e416180f083f33c4415b8f14833b1844234925d037d042e08582a1033907de04f806883a3471406f4011802243dc0108f14839f05f40e841bd814202340de41798492073a085c19d00423d0a031d2d30d5a018c048803880c71ab432b810b239a023405e8063019e05e42e1827680c71b6c031410b8d56042a0f8c05f0b7107be22281cd042905be050816e83cb154c0e2416f811a05ba0e6c681006e1e2a0a0c1410399077e95481cc83a70d3c0e6404b80960732087c10f039907169b581cc83870cbc0e641c186620732020c0410399026e04d81cc83734e2c0e641a59186073209bc1370399067e11181cc83230d1c0e64185845e07320afc245039900d601a81cc81c303840e64153847e07320a6c1b90399051695881cc8207040c0e6413f83be073209ec2a7039904c62b481cc825b0a340e6401980320732095c8810399047e99781cc822f227c0e6410b8cd60732083c13f039903f641f81cc81a30c0c0e640bd8fae073205cc5c1039902de94c81cc816b09d40e64007800e0732059d27b039902be66581cc815749a40e6408b81160732050c61b0399027e30e81cc811b17e40e640878c3e073203bc621039901ce0e181cc80df15240e640698c7a073202fc63b0399012631c81cc808f17fc0e6402d8bfa073200bc5fb0399004614f82df1e1d003e0e68549001e3d3414d8f50801f07342a4829f05a2453a001c1cd0bfe061c0e0823b07e6060c0078011002e4ae4001927b0ec200b420c87c303fe0bdc0ae83cd0bb24d2408b8f8d067d00b61cf81650059000e0e685ff07e6005c95c8011001e060c023839f039a0fcc11d818700e207fc0e092c7039a0ae40018187047610641f987c30bfe0a0c49983070d121a1c0954047839a07040088017249a17fc1f992b9001e060c11d8187008e086420c87c303fe01241b581ef0ec2027c156805f0156) (q (ReplayFast.packedGroup 6 0x74405d400b8a8a10440288011001607a401f804308d200cc45380308023027c028803b01fa010409880b9003e010c98d80108083027c028806d02c626143ea803f007603f409886fb003e00460c1821b0a8a010c23680bb024605fc008403f813e01b40b1898505ee044c0c58051007e1514208800b03d2012c021846d00e2145402f85e10f361e740cc4033813e014401f8545082202e401d800b03d214c402185e7022213542348041024e00c4019878b0f6e00ec19e842504d61e7c20e88f711ae0b343ac4043882207343c8878f0d1a0db401881cb0076485a020c701007e151420883e5055e0bc46dd81b500821b6c11c809f0bb617340c585df1192049c0ab4041813e0a2c0da82f107ca36ec0c183a502520abc2088041032211b40c686c51246047405687d2808306d40a792e5023a04ca01fc545030605640a087c0806b027c0a2809118e6130404a8de6804f027c098401f98e611aa00bc001239a065c3c840119966041c75683371e690036000800d00220e741cd84331b7e060c039801701be033c03d81f1012e026200bc0fd02750046008800d0002026c00080770262051405885a71b7e131a008c00d02d200440f6808726d9004608f8047010e051457e80c3073a01cc21992dd0276149406f80cf00f60262006c00d016a030c57e872b002201cc067801e802300340618001010e2bf49b6875d0846032429289090351003600880fb00220e6c263801700ee04c4006401780220e6c04d8000802300040d28001002e1cac008801f01fa001200fc15f00020e74219818318e6379c00f8fbf25b2143c476806b01d2075a00fc0df18e6379c00f80e9011a07cc0e288ad011d007e7ff8ff901f23d9200bc15f13460002008c72b08c601dc039800d828a00162d380b0800300d4002814901220002004c0c300250006037800d00020022006c2cd006a00141088031073a060c00b80af01be1cac040800d23ae03a4044400d810632040ef4001806a00141088031002200341668001002f1a54912816f02690006008800d03060b34039839d000a00d40188789031e02bc121872b042610cc21787810be608f40628000801b00440028035006213e427d8073031e09b4000c183073a001401a80310f1210cc06f80d301020004006401180de001401a8031007e004401382cd098e08340c780df002e0b2400f8293052d007e00285530082007a013c02d004d005e002803501e2037c04080bb059a131c106803f234a0844299801700ba02c41678083014e082c08c84d2802f46940e3801700060baa01fc035000a01bc009803f00620c94021823b07e61362021c20d01ba038c07285150062424c10891cb00860edc1fb80d901c21bec0fc818f00022eda021c0b3017e04aa01fc01300de001401a803105d60c9400183f31c7a04aa013cb1b0ee5005e0238035000a0844018827907320fbc0958219272a0e1457d85551f9e2e3a008c09f02a21a240ea8694801b04fc5a34009800a00d4174817901e100160028017001a024400480350022009c1cf82790429009e28d88e70832146401f8042802f00340488005006a0e6c039816525a6033c02b400d800a002403787ab059a04d2004c09f0012005c0344009806a02440e58005008a1eaa002c091014200d4002839d0736060c00481cb00d205140398017027603dc01381da80130024002839b112a060c1ce8091006a0144241851100e6003484980270176014c09d81e1009a10bc21980df03fe4712029c0a1006a0344308820100a9009e11b859124ba45ac0258196801b0014039851109060e6c04880a1006a00340b080df0102042402f894c801b028412b805f000a00241cd8895073a024401a843304020244024851101c216543c387510d1e003406f4009800a0e6c1ce80a10f2e00b400380af07d610ac39f87370f021b6c32d80090902144428d8305004e25343698204800b0244050803500a2014c0e58069028a02ec27f81fd032e475c002823703b6138c02640538902014404880350a360164096827902060bac1cf814d0ee22bbc02480530f0e071c02184190e7e1cdc1fb835702b9016606180910a22123c113808d01c2040410092a30f0d00d63c280510446016409281bb044e08a43418035039108a605b81c8844f08340584223818607220ddc1830f0627641cd839d0f0a014406f81bb00be01cc21980a303921034106822283930b340e4422396f2034c6578c4509ba2cd20ddc0910f0a027c0288131028a01648e68005041a06ec3d08cac844303f459a421f89c61384839420b87aa082a10ec24702fa05dc7de4219817a0856166872a842700c405e878700a2065a108c213056e0842109cceb05863972108c29f19c505ee367817a841f024401841c9898e001c39540018002093c0e4400184660002105c3e318e90806113821f0eae08446f2401185d200440bcc23101bd025e00c81c6810702341c24045813e051200cc0970306014418980c1008a072c028818300e64b0c06282e1003101c62628178803301cc0c1809f018a005496183e70702006490680830faa19fc18382d70dea12348ac80711129070e01d81c283ff443c13f41f18aca076c07c804c81df03bc12c41ed887203220b5c3e5073a10441788771044205ac131881c83ab1bd42e186f8836f075484441af8722) (ReplayFast.packedGroup 6 0x43c7811b000e042c3db803704f20064001803f05d203ca01bc035008e080c000878b030e001c06a82270e92007c00184c7009206b40d78c2e805300d4023820300021e3c0e688a6802b001c04d400d80a2001c02e8015001a00a401b803d0076080c01380bb059e0124058804b07aa1fec42e80e700ae05b4021c5a7098d00f6000800701764b4c07b803d00321b6c074804f0086083459a404fa5a604ec07b804f084e3b2404e8f6a809f4b4c02087f50ff21fec43f8861009613a410b810d09ce2c3a01ec2cf009203a402183d500a900de006801500ba014400385c301fa02ec167804901ee4b4c02183d50a520152014c4231562183c01480fd00020eb2014cab10846183c01b8afd00a2013c05d80c90186003402e803d00521a343c0805901fe083a02cc03b118e11fc3ae939d1bee069c091403d800e2ac4211860f006e2bf40f5400d802a0fb402f805b08462bf401e8ab10c1e00043c0878303ce00ec07e800d014a016460d867880b7001c00a805f098e014413c80bb00ba0b3c024804b07aa1fec42e80e700ae016c3a4800480bf014413c80bb00ba001c06187bd059e012c1ea87fb10ba0124073805791463142024c03f0f8e045200ac05d0312014400380e51606107c8d2814300be015c13c81d9059e010c025880b10121fe440080150382000407b92d300820b24213858d03021c2c388811900910056028883116fa0304032828506aa005466040578476107c58180e500c6015c09682090e22059a02bc05f1606050c8d2805d000e0b3c0258809100214a402b4065906208ec8d291ab273a07740c281b900024b4c0308cf31bf5018e02f8b0302864694072805d000e47d40e0815525a6018c167804b1012034c400839102420602031c0ab2172082202fc0510175012672c82708037012400d405980ce01d202bc29501bd015626980de80a7028c06f404d813e0542025ce8701bd012616d80de808b02a406f4043814e037a020c10501bd00fe0a380de807b42dc307803710a900d600381c6805706cc4d14025811a043a00fc08d020100260038008803300b421f4011808e0c02005c1b101bd001e0038001073a0e6c0c1803b01fa010403984330276006400f800b248a07c406f400b813e007c00c8007000200ec217843300e604c41cd80fd0082002c0c8839d030602e40c28011027a0032008c6b5076a00444a38714803f027c00c8183000e0e7400080fd027600ec219807303224b0c7df80df01d203ba00cc09f000e000401d842b086606441cd8183003e0064049401f813e001c000803b085610bc219807302620e6c07e8041001606441ce8183002208ec17a81ab04d90046395813b002203a42318f648017001c000800b00e6067a005c09f000e00040a2800b24ea077c3c084af016d002e04f8553028a0234003839d0002060c09b857b03ca1e040ba4007813e001c0a2808d00a200ec005810f0391002e04f8051000e051401d9225003e01cc00582150e8a023408b81bd02021dfc0ce8048803f027c003814500760144039808d0016060c032925d0aa6043c02587491c3d001e04f801f0f22001c0c88183004a04bc3af92ef0319009604f801f0f1e001c0c8800b004a014c10140258016009404f801f0f2200ac34380070322060c7df8193017600ec091803f006a05dc10f402b813e00f4003819103063efc0228043003e1e3c3c8802b07ca01cc1b2857f05ca0a0c0bd81c2807b001c01e82b5115a01ac0c24045813e007c3c780070322002c022804d00a706fc039805f00ca49742cb8948809b002c012809f000e064400f87910326011402187d50df6060c06280bb00be048c01f817d02ee087c07540458406001a021c1a5000d007e003800b003e0106039819f00c900960398e12803f027c01280070322060c03981bf098212e47df813103a600d400f87d5008500960038073033e027c0038191008204dc0c1812f25de01cc09c800b0e56118c00a80451d3d005603f80de800f002c0c1804d000e00540978073236207bc10a4015809a07340058183002a014c02880f70176037c040807d114e0092029c06700e6201a003c00b00e601040038165002b02440df4007813e0134003877f026201cc01687970016014c35586af010a00542ed855b26d20c12029c04d265202ba026c09f00161e443c78053015e01cc045813100821a5402a8dfb012201340df40558d72083a029c78f00a2024404f801703960124018851101be0854040858f021207ea026d25d0b2e22a4018400b80161dc43c781cd0f16160c19e8183084a01340b580910d921aac35780bd00c604ec13585e70f3e1edc3ac842d0839013604f800b00e600ec0a2819e807f073c09140158b3e054c25a81ee8017014401f80730016060c06280150faa035c96c8195037d00fe039800b030600fc3ea8035008a06fc021d245030602ec02180df014e08740668b06808b060c020872b0176037c05382cd0b4e0882021c0bb01be029c5794035808605c4019803502ee036a021cf7b02fe05f474f8033006b00d4699403f80e6002c57e8183007e0464020872b0df6004410380df094a124c220822510261fec5ad80ba8083060c91280f4807f027c039800b030606fc00f813100760242019cf6b02ee3d9200fc72b0df60044267844102963d940be8f7a8023))) (q (ReplayFast.packedGroup 4 0x1444166817701da131c2c8800e801301141068bb6800b002400382270012001c01d815f25e6004400284c68013002c028800701864694263801b05ce002401d80270176014437d8203008e068c0e88fa70b4e0a5a005c051000e003426380210076080c013804703461bec0058005234a0b9c5508fa700860a5a002c027000e001200ac2790ace07d40639215036d003600680150043001c015400d80a2001c0c4805d018a002c006803b02be0042006c0510186001c00b82270002001c016879704f2009c09d815b1eda00cc15085171edd000e0038003001a06240108029003e00ae1068c66803f0004028801f004900a60038012804300340018007007603f40af801108ba131a008c02b03810036003809b00a2001c000800d0f1e00840d093570022071a010c00301220004006878f039a001c3648a710d5e1aac08592d300721edc63b401980c2008403c400f9d3e00847be400d806a003c0288091005e00a2001c051001a00d40238203000600bc0488018805f00041f9812b0e3e0eb42344019800600d40238203003200a643780308033000c01a80470406003e00480470406000400386b9025a07dc2888227075a0ae4166802e800700d4023820300021e3c0e68fd3006a011c1018091005235f401a80470406014400783f303ee) (q (ReplayFast.packedGroup 2 0x1c247879700120034062918b0336017466392a1041a06fc0f18b790e7e1be4011841b0a2e1004020804d0fe6032c410400d801600140168797004e080c003848f00a2005c004800d25a614cc166820d098e008c00a804102e600d43fa87f9003a1fec4308aef0096039c58a400da5a6000400380191d4a) (ReplayFast.packedGroup 1 0x18005000e03f400980fd00020144003801f0206009448580530df60c5412182e6800b000c02880bb00160014016820325a6014400080270a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38427 : (runProg 6 (evenMask 217) (s38427,get4 s38427 0) p38427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z7182,(R u1 Z4 1)⟩,⟨Z981,Z4515,Z981,Z981⟩,⟨(R u29 Z1556 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6456,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3675,Z7490,(R u12 Z159 12)⟩,⟨Z1145,(R (R Z4714 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u103 Z1808 103),Z5768,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z3982 u72 72),Z7652,(R Z377 u16 16)⟩,⟨Z1316,Z5108,Z1316,Z1316⟩,⟨Z1968,Z6034,Z1968,Z1968⟩,⟨Z2787,Z6809,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4231,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1413,(R (R Z5303 u56 56) u120 120),Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z6218,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3082 124),Z6927,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7229,(R u65 Z30 65)⟩,⟨(R u20 Z1000 20),Z4551,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1594 93),Z5638,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z6496,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z255,Z3738,Z7513,Z255⟩,⟨Z1172,(R Z4799 u72 72),Z1172,Z1172⟩,⟨(R u44 Z1832 44),(R (R Z5812 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2587 49),Z6717,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4027 u72 72),Z7709,(R u12 Z471 12)⟩,⟨Z1344,(R (R Z5144 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u103 Z2016 103),Z6072,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z6830,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4342,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1469 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),Z6272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3169 64),Z6973,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7308,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z4606 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5675,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),Z6538,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3817,Z7540,(R Z295 u72 72)⟩,⟨Z1197,(R Z4849 u72 72),Z1197,Z1197⟩,⟨Z1863,Z5956,Z1863,Z1863⟩,⟨Z2628,Z6748,Z2628,Z2628⟩⟩,⟨⟨(R Z511 u76 76),Z4135,Z7774,(R Z511 u76 76)⟩,⟨Z1368,(R (R Z5188 u56 56) u120 120),Z1368,Z1368⟩,⟨(R (R Z2053 u39 39) u56 56),Z6130,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z2984 124),Z6851,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4406 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1493 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6378,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3261 u128 128),Z7041,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z7334,(R u1 Z103 1)⟩,⟨Z1124,Z4676,Z1124,Z1124⟩,⟨Z1756,(R (R Z5721 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6582,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3856,Z7585,(R u103 Z344 103)⟩,⟨Z1229,(R Z4888 u72 72),Z1229,Z1229⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨(R Z2755 u56 56),Z6769,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z559 u76 76),Z4186,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨(R u44 Z2150 44),Z6182,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3026 124),Z6892,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4470,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1509 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z7093,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7204,(R u1 Z18 1)⟩,⟨(R Z986 u84 84),Z4527,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1566 29),Z5608,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6464,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3690,Z7495,(R (R Z189 u72 72) u76 76)⟩,⟨Z1149,(R (R Z4719 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1819,(R (R Z5775 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6668,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3994 u72 72),Z7657,(R u1 Z408 1)⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨Z2828,Z6815,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4239 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1418 20),Z5420,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2199 44),Z6238,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6949,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7244,Z35⟩,⟨(R u20 Z1004 20),Z4563,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1627 u16 16),Z5646,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6504,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z263,Z3765,Z7518,Z263⟩,⟨Z1178,(R Z4807 u72 72),Z1178,Z1178⟩,⟨(R u44 Z1836 44),(R (R Z5843 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2591 49),Z6722,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,(R (R (R Z4034 u56 56) u72 72) u120 120),Z7735,Z491⟩,⟨Z1349,Z5158,Z1349,Z1349⟩,⟨(R u103 Z2025 103),Z6084,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2946,Z6835,Z2946,Z2946⟩⟩,⟨⟨Z722,(R (R Z4355 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1474 29),Z5464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2247 44),Z6286,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3202,Z6979,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,Z7312,(R u65 Z70 65)⟩,⟨Z1096,Z4615,Z1096,Z1096⟩,⟨Z1723,Z5697,Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z6550,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3823,Z7544,(R Z299 u72 72)⟩,⟨Z1201,(R Z4861 u72 72),Z1201,Z1201⟩,⟨(R Z1868 u108 108),Z5964,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6753,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4146,Z7792,(R u12 Z518 12)⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R u103 Z2058 103),Z6138,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z2988 124),Z6858,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4422,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3274 64),Z7056,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7341,(R u65 Z117 65)⟩,⟨Z1132,Z4686,Z1132,Z1132⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3874,Z7637,Z354⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z4894 u56 56) u72 72) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1947,Z6000,Z1947,Z1947⟩,⟨Z2769,Z6774,Z2769,Z2769⟩⟩,⟨⟨(R Z563 u76 76),Z4199,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1400,(R (R Z5264 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2161,Z6190,Z2161,Z2161⟩,⟨(R u124 Z3031 124),Z6905,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z928,Z4486,Z928,Z928⟩,⟨(R u93 Z1529 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z6432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,Z7109,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7209,(R u65 Z22 65)⟩,⟨(R u20 Z992 20),Z4534,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1580 93),Z5615,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6476,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3719,Z7503,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1158,(R Z4755 u72 72),Z1158,Z1158⟩,⟨(R u44 Z1823 44),Z5788,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2558 113),Z6680,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4007 u72 72),Z7689,(R u65 Z446 65)⟩,⟨Z1332,Z5122,Z1332,Z1332⟩,⟨(R u103 Z2004 103),Z6056,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2832 103),Z6820,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4251,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z5427 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6955,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z7251,(R u1 Z41 1)⟩,⟨(R u20 Z1008 20),(R (R Z4576 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u80 Z1646 80),Z5653,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6516,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩⟩,⟨⟨Z270,Z3793,Z7523,Z270⟩,⟨Z1183,(R Z4820 u72 72),Z1183,Z1183⟩,⟨Z1847,(R (R Z5853 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6731,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z503,(R Z4043 u72 72),Z7742,Z503⟩,⟨Z1354,Z5172,Z1354,Z1354⟩,⟨(R u103 Z2029 103),Z6106,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2969 u60 60),Z6840,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4370,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),Z5475,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6356,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z3208 u128 128),Z6989,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z7317,(R u1 Z89 1)⟩,⟨Z1111,Z4652,Z1111,Z1111⟩,⟨Z1736,(R (R Z5703 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6558,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3845,Z7568,(R Z322 u39 39)⟩,⟨(R u20 Z1206 20),(R Z4866 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z1905 109),Z5976,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6759,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z538,Z4162,Z7810,Z538⟩,⟨Z1384,Z5242,Z1384,Z1384⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨Z2997,Z6872,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4442,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6405,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z7083,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7351,(R u65 Z127 65)⟩,⟨Z1136,Z4692,Z1136,Z1136⟩,⟨(R Z1786 u39 39),(R (R Z5743 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2525 49),Z6612,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3880,Z7641,Z360⟩,⟨(R u93 Z1281 93),Z5068,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,Z6012,Z1951,Z1951⟩,⟨Z2779,Z6794,Z2779,Z2779⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4210,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1404,Z5278,Z1404,Z1404⟩,⟨Z2179,Z6198,Z2179,Z2179⟩,⟨(R u124 Z3035 124),Z6909,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4494,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1533 93),Z5572,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),Z6440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,Z7137,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7215,(R u65 Z26 65)⟩,⟨(R u20 Z996 20),(R (R Z4540 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1590 93),Z5632,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z6484,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,Z7508,(R u65 Z226 65)⟩,⟨Z1167,(R Z4774 u72 72),Z1167,Z1167⟩,⟨(R u44 Z1827 44),Z5801,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2577 49),Z6696,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z459,(R Z4013 u72 72),Z7700,Z459⟩,⟨Z1337,(R (R Z5134 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u103 Z2009 103),Z6064,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2895 49),Z6825,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z696,Z4322,Z696,Z696⟩,⟨(R u124 Z1443 124),Z5438,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),Z6258,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6960,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7270,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4595,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5659 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2470 80),Z6526,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z290,Z3810,Z7529,Z290⟩,⟨Z1192,(R Z4828 u72 72),Z1192,Z1192⟩,⟨Z1854,(R (R Z5864 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6738,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4123,Z7757,(R Z507 u76 76)⟩,⟨Z1358,(R (R Z5179 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2045,Z6120,Z2045,Z2045⟩,⟨(R u124 Z2975 124),Z6845,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4394,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,Z7022,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z7323,(R u1 Z99 1)⟩,⟨Z1118,Z4666,Z1118,Z1118⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨(R u113 Z2512 113),Z6570,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3852,Z7576,Z340⟩,⟨(R u20 Z1213 20),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z1917 109),Z5984,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6765,Z2731,Z2731⟩⟩,⟨⟨Z555,(R (R Z4174 u56 56) u120 120),Z555,Z555⟩,⟨Z1389,Z5252,Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z6170,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3022 u60 60),Z6885,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,Z7087,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z7385,Z139⟩,⟨Z1141,Z4702,Z1141,Z1141⟩,⟨(R Z1791 u39 39),Z5754,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z6622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3888,Z7647,Z369⟩,⟨(R u93 Z1293 93),Z5093,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,Z6020,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6801,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4219,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1409,(R (R Z5294 u56 56) u120 120),Z1409,Z1409⟩,⟨(R Z2184 u108 108),Z6210,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,Z6920,Z3044,Z3044⟩⟩,⟨⟨(R u20 Z941 20),Z4506,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1552,(R (R Z5582 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2356 109),Z6450,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,Z7176,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,Z7185,(R u1 Z6 1)⟩,⟨(R Z983 u84 84),Z4518,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1557 29),Z5598,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z6458,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3677,Z7491,(R u20 Z160 20)⟩,⟨Z1146,(R (R Z4715 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u103 Z1809 103),(R (R Z5770 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z3983 u72 72),Z7654,(R Z378 u16 16)⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨Z1969,Z6035,Z1969,Z1969⟩,⟨(R (R Z2810 u39 39) u56 56),Z6810,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4234,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨Z2189,Z6220,Z2189,Z2189⟩,⟨(R u124 Z3087 124),Z6946,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7230,(R u65 Z31 65)⟩,⟨(R u20 Z1001 20),Z4554,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1595 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6498,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z258,Z3741,Z7514,Z258⟩,⟨Z1173,(R Z4803 u72 72),Z1173,Z1173⟩,⟨(R u44 Z1833 44),(R (R Z5813 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2588 49),Z6719,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4028 u72 72),Z7724,(R u12 Z472 12)⟩,⟨Z1345,Z5148,Z1345,Z1345⟩,⟨(R u103 Z2021 103),Z6078,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2934 113),Z6831,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4348,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1470 29),Z5455,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨(R u64 Z3172 64),Z6974,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,Z7309,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z4607 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z6540,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3818,Z7541,(R Z296 u72 72)⟩,⟨Z1198,(R Z4854 u72 72),Z1198,Z1198⟩,⟨(R Z1865 u108 108),Z5958,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6750,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z512,Z4138,Z7782,Z512⟩,⟨Z1369,(R (R Z5189 u56 56) u120 120),Z1369,Z1369⟩,⟨(R (R Z2055 u39 39) u56 56),Z6132,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z2985 124),Z6852,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4407 u56 56) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1494 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z6380,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,Z7042,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7335,(R u1 Z104 1)⟩,⟨Z1125,(R (R Z4678 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1758,Z5732,Z1758,Z1758⟩,⟨(R u113 Z2517 113),Z6584,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3861,Z7618,(R u103 Z345 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4889 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1940,Z5994,Z1940,Z1940⟩,⟨(R Z2756 u56 56),Z6770,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z560 u76 76),Z4187,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1394,Z5258,Z1394,Z1394⟩,⟨(R u44 Z2151 44),Z6184,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3028 124),Z6893,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z908,Z4474,Z908,Z908⟩,⟨(R u29 Z1510 29),Z5552,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6426,Z2329,Z2329⟩,⟨Z3335,Z7095,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7205,(R u65 Z19 65)⟩,⟨Z988,Z4528,Z988,Z988⟩,⟨(R u29 Z1567 29),Z5610,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),Z6470,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3691,Z7496,(R (R Z190 u72 72) u84 84)⟩,⟨Z1151,(R (R Z4720 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u44 Z1820 44),(R (R Z5779 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2555 113),Z6674,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3998 u72 72),Z7658,(R u65 Z434 65)⟩,⟨Z1328,Z5116,Z1328,Z1328⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨(R u103 Z2829 103),Z6816,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4246,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1419 12),Z5421,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6950,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7246,(R u1 Z36 1)⟩,⟨(R u20 Z1005 20),Z4567,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u80 Z1638 80),(R (R Z5648 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6510,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z267,Z3767,Z7519,Z267⟩,⟨Z1179,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1179,Z1179⟩,⟨Z1837,Z5845,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6723,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z492,(R (R (R Z4035 u56 56) u72 72) u120 120),Z7736,Z492⟩,⟨Z1350,Z5160,Z1350,Z1350⟩,⟨(R u103 Z2026 103),Z6086,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2965,Z6836,Z2965,Z2965⟩⟩,⟨⟨Z724,(R (R Z4356 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1477 29),Z5466,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6350,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3205 u128 128),Z6982,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7314,(R u65 Z71 65)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨Z1733,(R (R Z5698 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2502 49),Z6552,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z300,Z3830,Z7552,Z300⟩,⟨(R u20 Z1202 20),(R Z4862 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1869 u108 108),Z5966,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2681,Z6755,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z519 12),Z4151,Z7794,(R u12 Z519 12)⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨(R u103 Z2061 103),Z6140,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2990,Z6860,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4426,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1498 93),Z5521,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3280 64),Z7057,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7344,(R u65 Z118 65)⟩,⟨Z1133,Z4687,Z1133,Z1133⟩,⟨Z1762,Z5738,Z1762,Z1762⟩,⟨Z2522,Z6606,Z2522,Z2522⟩⟩,⟨⟨Z356,Z3875,Z7638,Z356⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1948,Z6006,Z1948,Z1948⟩,⟨Z2770,Z6776,Z2770,Z2770⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨Z1401,Z5270,Z1401,Z1401⟩,⟨Z2170,Z6191,Z2170,Z2170⟩,⟨(R u124 Z3032 124),Z6906,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z929,Z4487,Z929,Z929⟩,⟨(R u93 Z1530 93),Z5567,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6434,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7210,(R u65 Z23 65)⟩,⟨(R u20 Z993 20),Z4536,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1581 93),Z5616,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6478,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,Z3724,Z7504,Z194⟩,⟨Z1160,(R Z4758 u72 72),Z1160,Z1160⟩,⟨Z1824,Z5797,Z1824,Z1824⟩,⟨Z2574,Z6682,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z447 65),(R Z4009 u72 72),Z7692,(R u65 Z447 65)⟩,⟨Z1333,(R (R Z5123 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u103 Z2006 103),Z6058,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2833 103),Z6821,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z693 u16 16),Z4314,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5433,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2231,Z6252,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6956,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7259,(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),Z4583,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u80 Z1649 80),Z5654,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6518,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩⟩,⟨⟨Z272,Z3794,Z7525,Z272⟩,⟨Z1184,(R Z4821 u72 72),Z1184,Z1184⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z6732,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z504,(R Z4046 u72 72),Z7743,Z504⟩,⟨Z1355,Z5173,Z1355,Z1355⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨(R Z2970 u60 60),Z6842,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4374,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6358,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3209,Z6992,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,Z7318,(R u1 Z90 1)⟩,⟨Z1114,(R (R Z4658 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1737,(R (R Z5704 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3847,Z7570,(R Z323 u39 39)⟩,⟨(R u20 Z1207 20),(R Z4867 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z1906 109),Z5978,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6760,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z4163,Z7835,Z550⟩,⟨Z1385,(R (R Z5243 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z6874,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4444,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6406,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7357,(R u65 Z128 65)⟩,⟨Z1137,(R (R Z4694 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z1787 u39 39),Z5745,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z6614,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z363,Z3881,Z7643,Z363⟩,⟨(R u93 Z1286 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,Z6014,Z1953,Z1953⟩,⟨Z2780,Z6795,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z573 12),Z4211,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1406,Z5279,Z1406,Z1406⟩,⟨Z2180,Z6200,Z2180,Z2180⟩,⟨Z3038,Z6911,Z3038,Z3038⟩⟩,⟨⟨(R Z933 u84 84),Z4496,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1534 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z6442,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3392,Z7165,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7216,(R u65 Z27 65)⟩,⟨(R u20 Z997 20),Z4546,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1591 93),Z5633,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6486,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7509,(R u65 Z232 65)⟩,⟨Z1169,(R Z4775 u72 72),Z1169,Z1169⟩,⟨Z1828,(R (R Z5803 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6713,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4016 u72 72),Z7702,(R u12 Z460 12)⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨(R u103 Z2010 103),Z6066,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2921 113),Z6826,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4333,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u124 Z1446 124),(R (R Z5439 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2237 u108 108),Z6262,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6966,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7281,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4599,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),Z6528,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z291,Z3813,Z7531,Z291⟩,⟨Z1193,(R Z4831 u72 72),Z1193,Z1193⟩,⟨Z1856,(R (R Z5865 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6739,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4130,Z7761,(R Z508 u76 76)⟩,⟨Z1359,(R (R Z5183 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2048,Z6122,Z2048,Z2048⟩,⟨(R u124 Z2976 124),Z6846,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z760 80),Z4399,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1490 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3258 u128 128),Z7029,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7330,(R u1 Z100 1)⟩,⟨Z1119,Z4668,Z1119,Z1119⟩,⟨Z1752,(R (R Z5713 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2513 113),Z6572,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3853,Z7578,(R u103 Z341 103)⟩,⟨Z1215,(R Z4874 u72 72),Z1215,Z1215⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨Z2734,Z6766,Z2734,Z2734⟩⟩,⟨⟨Z556,(R (R Z4175 u56 56) u120 120),Z556,Z556⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z6172,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z6887,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4454 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6414,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z7390,Z141⟩,⟨Z1142,Z4704,Z1142,Z1142⟩,⟨(R u103 Z1796 103),(R (R Z5757 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6624,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3889,Z7648,Z372⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z6803,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4226,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1410,Z5297,Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z6212,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3045,Z6921,Z3045,Z3045⟩⟩,⟨⟨Z962,Z4507,Z962,Z962⟩,⟨Z1553,(R (R Z5583 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z6451,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3397,Z7177,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7202,(R u1 Z8 1)⟩,⟨(R Z984 u84 84),Z4519,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),Z5601,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6460,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z3679,Z7492,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1147,(R (R Z4716 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1815,Z5772,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6664,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z3990 u72 72),Z7655,(R Z379 u16 16)⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨Z1971,Z6036,Z1971,Z1971⟩,⟨(R Z2813 u39 39),Z6812,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4236,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1415 20),(R (R Z5308 u56 56) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2197 44),Z6224,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3093 124),Z6947,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7232,(R u65 Z32 65)⟩,⟨(R u20 Z1002 20),Z4555,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1606,(R (R Z5643 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6500,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z261,Z3756,Z7516,Z261⟩,⟨Z1175,(R Z4804 u72 72),Z1175,Z1175⟩,⟨Z1834,Z5838,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6720,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4030 u72 72),Z7725,(R u12 Z475 12)⟩,⟨Z1347,Z5150,Z1347,Z1347⟩,⟨(R u103 Z2022 103),Z6080,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z6833,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z714,Z4350,Z714,Z714⟩,⟨(R u29 Z1472 29),Z5459,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2244 44),Z6276,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3183,Z6976,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,Z7310,(R u65 Z68 65)⟩,⟨Z1091,(R (R Z4608 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5689 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),Z6546,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3820,Z7542,(R Z297 u72 72)⟩,⟨Z1199,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1199,Z1199⟩,⟨(R Z1866 u108 108),Z5960,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2662 124),Z6751,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4142,Z7785,(R u12 Z513 12)⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨(R Z2056 u56 56),Z6134,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z2986 124),Z6854,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4414,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1495 93),Z5511,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3267 64),Z7045,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7337,(R u65 Z115 65)⟩,⟨Z1127,(R (R Z4679 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1759,Z5733,Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3866,Z7625,(R u103 Z346 103)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z4890 u56 56) u72 72) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z6771,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z561 u76 76),Z4194,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1395,Z5259,Z1395,Z1395⟩,⟨(R u44 Z2152 44),Z6186,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3029 124),Z6901,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z926,Z4478,Z926,Z926⟩,⟨(R u93 Z1527 93),Z5553,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7206,(R u65 Z20 65)⟩,⟨(R u20 Z990 20),Z4530,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1568 29),Z5611,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z6472,Z2382,Z2382⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3710,Z7501,(R (R Z191 u76 76) u84 84)⟩,⟨Z1154,Z4730,Z1154,Z1154⟩,⟨Z1821,(R (R Z5784 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4002 u72 72),Z7674,(R u65 Z440 65)⟩,⟨Z1329,Z5117,Z1329,Z1329⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u103 Z2830 103),Z6818,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5422,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2215,Z6244,Z2215,Z2215⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6951,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7248,(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),(R (R Z4574 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u80 Z1640 80),(R (R Z5649 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2424 109),Z6512,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z268,Z3769,Z7520,Z268⟩,⟨Z1180,(R Z4815 u72 72),Z1180,Z1180⟩,⟨(R u44 Z1838 44),(R (R Z5848 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z495,(R (R (R Z4036 u56 56) u72 72) u120 120),Z7737,Z495⟩,⟨Z1352,(R (R Z5161 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u103 Z2027 103),Z6090,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2967 u60 60),Z6837,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4362,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6352,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R Z3206 u128 128),Z6984,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3578,Z7315,Z87⟩,⟨Z1107,Z4619,Z1107,Z1107⟩,⟨Z1734,Z5700,Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z6554,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,Z3842,Z7559,Z308⟩,⟨Z1203,(R Z4863 u72 72),Z1203,Z1203⟩,⟨(R Z1870 u108 108),Z5968,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2682 49),Z6756,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4155,Z7803,(R u12 Z522 12)⟩,⟨Z1382,Z5237,Z1382,Z1382⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨Z2991,Z6861,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4430,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1499 93),Z5522,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6402,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z7060,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7348,(R u65 Z125 65)⟩,⟨Z1134,Z4690,Z1134,Z1134⟩,⟨Z1763,(R (R Z5739 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6608,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3877,Z7639,Z357⟩,⟨Z1254,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1254,Z1254⟩,⟨Z1949,Z6008,Z1949,Z1949⟩,⟨Z2777,Z6777,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z567 12),Z4203,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1402,Z5271,Z1402,Z1402⟩,⟨Z2171,Z6192,Z2171,Z2171⟩,⟨(R u124 Z3033 124),Z6907,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4490,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,Z7112,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7212,(R u65 Z24 65)⟩,⟨(R u20 Z994 20),(R (R Z4538 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1582 93),Z5618,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6480,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3725,Z7506,(R u1 Z195 1)⟩,⟨Z1161,(R Z4761 u72 72),Z1161,Z1161⟩,⟨Z1825,(R (R Z5798 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2575,Z6684,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z452 65),(R Z4010 u72 72),Z7694,(R u65 Z452 65)⟩,⟨Z1335,Z5131,Z1335,Z1335⟩,⟨(R u103 Z2007 103),Z6060,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2835 u120 120),Z6823,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4316,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5434,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2232,Z6254,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6957,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7263,(R u1 Z44 1)⟩,⟨(R u20 Z1015 20),Z4587,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1654 u128 128),Z5656,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2449 64),Z6520,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z281,Z3795,Z7526,Z281⟩,⟨Z1187,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1187,Z1187⟩,⟨Z1850,(R (R Z5858 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6736,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z505,(R Z4047 u72 72),Z7745,Z505⟩,⟨Z1356,(R (R Z5174 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2041,Z6116,Z2041,Z2041⟩,⟨(R Z2972 u60 60),Z6843,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4378,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6360,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z7320,(R u1 Z91 1)⟩,⟨Z1116,(R (R Z4659 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1749,Z5708,Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6562,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3848,Z7572,(R Z324 u39 39)⟩,⟨Z1209,(R Z4869 u72 72),Z1209,Z1209⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5980,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6761,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,Z4166,Z7844,Z551⟩,⟨Z1386,Z5247,Z1386,Z1386⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z6875,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5531,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7085,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7364,(R u65 Z129 65)⟩,⟨Z1138,(R (R Z4695 u56 56) u120 120),Z1138,Z1138⟩,⟨(R Z1788 u39 39),(R (R Z5748 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3885,Z7644,Z365⟩,⟨(R u93 Z1287 93),Z5091,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z6016,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z6798,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4215,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1407,(R (R Z5281 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2182,Z6202,Z2182,Z2182⟩,⟨Z3041,Z6912,Z3041,Z3041⟩⟩,⟨⟨Z934,(R (R Z4498 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1535 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z6444,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3393,Z7174,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,Z7224,(R u65 Z28 65)⟩,⟨(R u20 Z998 20),Z4547,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1592 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6488,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z244,Z3735,Z7510,Z244⟩,⟨Z1170,(R Z4778 u72 72),Z1170,Z1170⟩,⟨(R u44 Z1829 44),(R (R Z5807 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2579 49),Z6714,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z465,(R Z4022 u72 72),Z7703,Z465⟩,⟨Z1342,Z5139,Z1342,Z1342⟩,⟨(R u103 Z2013 103),Z6068,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2927 113),Z6827,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4334,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u124 Z1452 124),Z5448,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2238 u108 108),Z6264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6971,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7285,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4604,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6534,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z293,Z3814,Z7533,Z293⟩,⟨Z1195,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1195,Z1195⟩,⟨Z1857,(R (R Z5871 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6740,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4132,Z7770,(R Z509 u76 76)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨(R (R Z2051 u39 39) u56 56),Z6124,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2979,Z6848,Z2979,Z2979⟩⟩,⟨⟨Z776,Z4402,Z776,Z776⟩,⟨(R u93 Z1491 93),Z5501,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z6370,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3259 u128 128),Z7037,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z7332,(R u1 Z101 1)⟩,⟨Z1121,Z4670,Z1121,Z1121⟩,⟨Z1753,Z5716,Z1753,Z1753⟩,⟨(R u113 Z2514 113),Z6578,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3854,Z7582,(R u103 Z342 103)⟩,⟨(R u20 Z1218 20),(R Z4883 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1928,Z5988,Z1928,Z1928⟩,⟨Z2742,Z6767,Z2742,Z2742⟩⟩,⟨⟨Z557,Z4182,Z557,Z557⟩,⟨Z1391,(R (R Z5254 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2133,Z6178,Z2133,Z2133⟩,⟨(R Z3024 u60 60),Z6889,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5542,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3326,Z7091,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3671,Z7395,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1143,Z4706,Z1143,Z1143⟩,⟨(R u103 Z1797 103),Z5759,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z3978 u72 72),Z7649,(R Z374 u16 16)⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z1966,Z6024,Z1966,Z1966⟩,⟨Z2785,Z6806,Z2785,Z2785⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4227,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨(R Z2186 u108 108),Z6214,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,Z6922,Z3051,Z3051⟩⟩,⟨⟨Z979,Z4510,Z979,Z979⟩,⟨(R u29 Z1554 29),Z5587,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z6452,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3452,Z7203,(R u1 Z14 1)⟩,⟨(R Z985 u84 84),Z4526,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),Z6462,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3689,Z7493,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1148,(R (R Z4718 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1818,Z5773,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6666,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,(R Z3992 u72 72),Z7656,Z406⟩,⟨Z1323,(R (R Z5111 u56 56) u120 120),Z1323,Z1323⟩,⟨Z1972,Z6038,Z1972,Z1972⟩,⟨(R u103 Z2827 103),Z6813,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4238 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z5309 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 Z2198 44),Z6226,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6948,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7233,(R u65 Z34 65)⟩,⟨(R u20 Z1003 20),Z4556,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u64 Z1624 64),Z5645,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2421 109),Z6502,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z262,Z3763,Z7517,Z262⟩,⟨Z1177,(R Z4806 u72 72),Z1177,Z1177⟩,⟨(R u44 Z1835 44),(R (R Z5839 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2590 49),Z6721,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,(R Z4031 u72 72),Z7733,Z478⟩,⟨Z1348,(R (R Z5153 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u103 Z2024 103),Z6082,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2942,Z6834,Z2942,Z2942⟩⟩,⟨⟨Z715,(R (R Z4354 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1473 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6278,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3201,Z6977,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7311,(R u65 Z69 65)⟩,⟨Z1095,Z4614,Z1095,Z1095⟩,⟨Z1712,(R (R Z5694 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2496 49),Z6548,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z298,Z3821,Z7543,Z298⟩,⟨Z1200,(R Z4859 u72 72),Z1200,Z1200⟩,⟨Z1867,Z5962,Z1867,Z1867⟩,⟨(R u124 Z2668 124),Z6752,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z516 12),Z4143,Z7789,(R u12 Z516 12)⟩,⟨Z1374,(R (R Z5218 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u103 Z2057 103),Z6136,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z2987 124),Z6857,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4418,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3268 64),Z7054,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7340,(R u65 Z116 65)⟩,⟨Z1128,(R (R Z4680 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1760,(R (R Z5734 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6592,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,Z7635,(R Z347 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4893 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1946,Z5998,Z1946,Z1946⟩,⟨Z2768,Z6773,Z2768,Z2768⟩⟩,⟨⟨(R Z562 u76 76),Z4198,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1396,Z5263,Z1396,Z1396⟩,⟨Z2156,Z6188,Z2156,Z2156⟩,⟨(R u124 Z3030 124),Z6903,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z927,Z4479,Z927,Z927⟩,⟨(R u93 Z1528 93),Z5554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7207,(R u65 Z21 65)⟩,⟨(R u20 Z991 20),Z4531,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1569 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6474,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3718,Z7502,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1155,Z4731,Z1155,Z1155⟩,⟨Z1822,(R (R Z5785 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6678,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u72 72),Z7680,(R u65 Z441 65)⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨Z1976,Z6054,Z1976,Z1976⟩,⟨Z2831,Z6819,Z2831,Z2831⟩⟩,⟨⟨Z671,Z4250,Z671,Z671⟩,⟨(R u20 Z1424 20),Z5426,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6953,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,Z7249,(R u1 Z40 1)⟩,⟨(R u20 Z1007 20),(R (R Z4575 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u80 Z1644 80),Z5652,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z6514,Z2435,Z2435⟩⟩,⟨⟨Z269,Z3773,Z7522,Z269⟩,⟨Z1181,(R Z4816 u72 72),Z1181,Z1181⟩,⟨Z1845,(R (R Z5849 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6729,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,(R Z4042 u72 72),Z7739,Z502⟩,⟨Z1353,Z5163,Z1353,Z1353⟩,⟨(R u103 Z2028 103),Z6102,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2968 u60 60),Z6839,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4366,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),Z5474,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2253 44),Z6354,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3207 u128 128),Z6987,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7316,Z88⟩,⟨Z1108,Z4651,Z1108,Z1108⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6556,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z321,Z3843,Z7567,Z321⟩,⟨Z1204,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1204,Z1204⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5974,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6758,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,Z4156,Z7806,Z531⟩,⟨Z1383,Z5241,Z1383,Z1383⟩,⟨(R (R Z2082 u72 72) u120 120),Z6148,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2992,Z6869,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4434,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6404,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z7082,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7349,(R u65 Z126 65)⟩,⟨Z1135,Z4691,Z1135,Z1135⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6610,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3879,Z7640,Z359⟩,⟨(R u29 Z1255 29),Z5067,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z6010,Z1950,Z1950⟩,⟨Z2778,Z6793,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z568 12),Z4206,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1403,(R (R Z5273 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2172,Z6194,Z2172,Z2172⟩,⟨(R u124 Z3034 124),Z6908,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4491,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1532 93),Z5570,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6438,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3384,Z7120,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7213,(R u65 Z25 65)⟩,⟨(R u20 Z995 20),(R (R Z4539 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1583 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6482,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z7507,(R u65 Z221 65)⟩,⟨Z1164,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1164,Z1164⟩,⟨(R u44 Z1826 44),Z5800,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,(R Z4012 u72 72),Z7699,Z455⟩,⟨Z1336,Z5133,Z1336,Z1336⟩,⟨(R u103 Z2008 103),Z6062,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2893,Z6824,Z2893,Z2893⟩⟩,⟨⟨(R Z695 u16 16),Z4318,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,Z5436,Z1440,Z1440⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6959,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z7267,(R u1 Z45 1)⟩,⟨Z1042,Z4594,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6524,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z283,Z3799,Z7527,Z283⟩,⟨Z1190,(R Z4824 u72 72),Z1190,Z1190⟩,⟨Z1851,(R (R Z5859 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6737,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4122,Z7754,(R Z506 u76 76)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2043,Z6118,Z2043,Z2043⟩,⟨(R u124 Z2973 124),Z6844,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4386,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1488 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6362,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u64 Z3216 64),Z7011,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7321,(R u1 Z92 1)⟩,⟨Z1117,(R (R Z4660 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1750,Z5710,Z1750,Z1750⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3850,Z7573,(R Z325 u39 39)⟩,⟨(R u20 Z1212 20),(R Z4870 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5982,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6762,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,Z4167,Z7846,Z554⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨(R u109 Z2116 109),Z6158,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3020 u60 60),Z6876,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5532,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7086,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7367,(R u65 Z130 65)⟩,⟨Z1140,(R (R Z4696 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1789,(R (R Z5749 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6620,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3887,Z7646,Z366⟩,⟨(R u93 Z1292 93),Z5092,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z6800,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4218,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1408,Z5283,Z1408,Z1408⟩,⟨(R Z2183 u108 108),Z6204,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,Z6918,Z3043,Z3043⟩⟩,⟨⟨Z936,(R (R Z4499 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1536 93),Z5579,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6449,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3394,Z7175,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,Z7227,(R u65 Z29 65)⟩,⟨(R u20 Z999 20),Z4550,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1593 93),Z5637,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6494,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z247,Z3737,Z7512,Z247⟩,⟨Z1171,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1171,Z1171⟩,⟨Z1830,Z5809,Z1830,Z1830⟩,⟨(R u49 Z2586 49),Z6715,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z466,(R Z4023 u72 72),Z7707,Z466⟩,⟨Z1343,Z5141,Z1343,Z1343⟩,⟨(R u103 Z2015 103),Z6070,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2928 113),Z6829,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4336,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5449,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2239 u108 108),Z6270,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,Z6972,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7307,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z4605 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5671,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3816,Z7537,(R Z294 u72 72)⟩,⟨Z1196,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1196,Z1196⟩,⟨Z1860,Z5954,Z1860,Z1860⟩,⟨Z2626,Z6746,Z2626,Z2626⟩⟩,⟨⟨Z510,Z4134,Z7771,Z510⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨(R Z2052 u39 39),Z6126,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 Z2983 124),Z6850,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4404,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1492 93),Z5502,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z6372,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3260 u128 128),Z7039,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,Z7333,(R u1 Z102 1)⟩,⟨Z1122,Z4671,Z1122,Z1122⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3855,Z7583,Z343⟩,⟨(R Z1225 u56 56),(R (R (R Z4885 u56 56) u72 72) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1936,Z5990,Z1936,Z1936⟩,⟨Z2754,Z6768,Z2754,Z2754⟩⟩,⟨⟨Z558,Z4183,Z558,Z558⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z3025,Z6890,Z3025,Z3025⟩⟩,⟨⟨Z883,Z4466,Z883,Z883⟩,⟨(R u29 Z1508 29),Z5545,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,Z7092,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3672,Z7489,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1144,Z4708,Z1144,Z1144⟩,⟨Z1799,Z5760,Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3979 u72 72),Z7650,(R Z375 u16 16)⟩,⟨Z1315,(R (R Z5098 u56 56) u120 120),Z1315,Z1315⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6807,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4230,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1412,(R (R Z5299 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2187,Z6216,Z2187,Z2187⟩,⟨(R u124 Z3080 124),Z6924,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z980,Z4511,Z980,Z980⟩,⟨(R u29 Z1555 29),Z5593,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6454,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3433,Z7180,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38427 ok38427)
