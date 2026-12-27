import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 11068532865973856010252) (lf 116561655005256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132676) (lf 108861583835156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029)) (node (node (lf 1122439) (lf 100065222246416) (lf 1122439) (lf 1122439)) (node (lf 65424767508503) (lf 1130511268676403222) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 1153029267752779812) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867061)) (node (node (lf 14026940557) (lf 136352327729216) (lf 14026940557) (lf 14026940557)) (node (lf 4362575925) (lf 7674512142180183867400) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 8560181064089500958776) (lf 8389402717) (lf 8389402717)) (lf 136905641238713)) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575462789254) (lf 17181016076) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7986864231) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 136353669906516) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1153035863748902932) (lf 6510223437) (lf 6510223437)) (lf 9298240007367613317292)) (node (node (lf 13624500363) (lf 94568603549726) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 12349300792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 8560226090190170095654) (lf 122609976533143) (lf 122609976533143)) (lf 136905641205973)) (node (node (lf 14295408787) (lf 136353669906516) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 127552476479496) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 8707755023276515573828) (lf 6376054815) (lf 6376054815)) (lf 141304224719069)) (node (node (lf 12148121765) (lf 109962840309806) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 6124985643284297842702) (lf 57729259970569) (lf 57729259970569)) (lf 9076870068535266164902) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 936833943771676680) (lf 16308936883) (lf 16308936883)) (node (lf 62127843385361) (lf 134150485868566) (lf 62127843385361) (lf 62127843385361)) (lf 62129722695761)) (node (node (lf 918828891447050372) (lf 109962706092076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515703) (lf 16510050422) (lf 1515703) (lf 1515703)) (node (lf 8120967253) (lf 130855037943876) (lf 8120967253) (lf 8120967253)) (lf 136905775538391)) (node (node (lf 12282159239) (lf 7895990176750040891422) (lf 12282159239) (lf 12282159239)) (node (lf 175926223011896) (lf 7674737322161552801800) (lf 175926223011896) (lf 175926223011896)) (node (lf 1594336947366314084) (lf 1153056757691367492) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141303419248833)) (node (node (lf 100617059360903) (lf 9298167918430513791028) (lf 100617059360903) (lf 100617059360903)) (node (lf 936859236700815496) (lf 101164599672846) (lf 936859236700815496) (lf 936859236700815496)) (lf 132506789388489) (lf 3375425))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1130494775464869902) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1153035863883120662) (lf 5839167571) (lf 5839167571)) (lf 1153054011731837136)) (node (node (lf 783713206178758790) (lf 112162266251316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 140751448268880) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 17181573200) (lf 1810635) (lf 1810635)) (lf 66528440393785)) (node (node (lf 12416376969) (lf 9298113863140357341214) (lf 12416376969) (lf 12416376969)) (node (lf 117111478853765) (lf 1153055654153191432) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8781695128555888640080) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1044936279761125512) (lf 109964048269376) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939109294114897932) (lf 7674737325460087685134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15772246187) (lf 3391821)))) (node (node (node (node (lf 1161938600137375748) (lf 3539297) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304812884133) (lf 131954818023496) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 130851816718356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091597)) (node (node (lf 13490004101) (lf 7822320286348798918672) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 1130537656955863062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 107763280150566) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 112434676557187077582389332)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 8707538817509052563464) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 9002947957855609290808) (lf 15101305045) (lf 15101305045)) (lf 1121531563521933496)) (node (node (lf 1302673) (lf 7822338316140471222316) (lf 1302673) (lf 1302673)) (node (lf 4899528773) (lf 7674728317161321299980) (lf 4899528773) (lf 4899528773)) (lf 7986798631) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 136354475212896) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 90170020102166) (lf 7583965257) (lf 7583965257)) (lf 132507192090799)) (node (node (lf 9887797121270128132100) (lf 109961766567966) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279136309) (lf 13288824902) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 1153055656166457382) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104664461493)) (node (node (lf 14295670933) (lf 136353804124246) (lf 14295670933) (lf 14295670933)) (node (lf 12953575607) (lf 135249057988616) (lf 12953575607) (lf 12953575607)) (node (lf 123160269340830) (lf 8707800059272789360708) (lf 123160269340830) (lf 123160269340830)) (lf 9445872513900345131228)) (node (node (lf 15369412773) (lf 9150593962542034059310) (lf 15369412773) (lf 15369412773)) (node (lf 7047028745) (lf 9076464695083194810382) (lf 7047028745) (lf 7047028745)) (lf 13282196226605860044900) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849682) (lf 1130538755527983112) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724066449) (lf 7674674279463350894614) (lf 114912724066449) (lf 114912724066449)) (lf 141303419363565)) (node (node (lf 2080514063) (lf 136350985551916) (lf 2080514063) (lf 2080514063)) (node (lf 136902151184565) (lf 1130511270958104632) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549291054145634376) (lf 114362497499206) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 136905775308983)) (node (node (lf 118208171532435) (lf 95668115193886) (lf 118208171532435) (lf 118208171532435)) (node (lf 17248559289) (lf 8560226073697495678984) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 9002947965552190685254) (lf 1925351) (lf 1925351)) (lf 1157563658807279808)) (node (node (lf 11208532105) (lf 9150449851752004452406) (lf 11208532105) (lf 11208532105)) (node (lf 630859) (lf 127552879132686) (lf 630859) (lf 630859)) (lf 15638241481) (lf 3506497))) (node (node (node (lf 13356032135) (lf 9150296708473952649232) (lf 13356032135) (lf 13356032135)) (node (lf 103915996881045) (lf 1130493676355878932) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 91270471270436) (lf 16309215443) (lf 16309215443)) (lf 7986913395)) (node (node (lf 44531361898505) (lf 1474612) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056381) (lf 1130538762775740532) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 17181769832) (lf 1827019) (lf 1827019)) (lf 8121131113)) (node (node (lf 101165137297544) (lf 9298275992726942973982) (lf 101165137297544) (lf 101165137297544)) (node (lf 954875284611965060) (lf 8559928838321111941132) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241445) (lf 1153052360450097232) (lf 15638241445) (lf 15638241445)) (lf 3260681)) (node (node (lf 11745468587) (lf 9150539929242110165056) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 8560226076996030562318) (lf 130305886871749) (lf 130305886871749)) (lf 62129722662957) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 9150593979034708475980) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436399631) (lf 7305793440084505690132) (lf 5436399631) (lf 5436399631)) (lf 139104127590573)) (node (node (lf 1646729) (lf 9150503874056812068880) (lf 1646729) (lf 1646729)) (node (lf 135801968418983) (lf 891802896575283236) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667591) (lf 129753513033766) (lf 7986667591) (lf 7986667591)) (lf 136905641320661)) (node (node (lf 14161207443) (lf 1638472) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 1153011673687425032) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 9076843020541638803512) (lf 16980353237) (lf 16980353237)) (lf 2072827)) (node (node (lf 1843345) (lf 9150593961442522431532) (lf 1843345) (lf 1843345)) (node (lf 44535120453641) (lf 9076689873965052117004) (lf 44535120453641) (lf 44535120453641)) (lf 15638257863) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3211639) (lf 11074084997) (lf 11074084997)) (node (lf 1071952929991475342) (lf 698136016694919176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583965201) (lf 7674593214670058078230) (lf 7583965201) (lf 7583965201)) (lf 1080995317913796782)) (node (node (lf 95117487743109) (lf 131951999451166) (lf 95117487743109) (lf 95117487743109)) (node (lf 1405189058732695606) (lf 15570526312) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9076798001593970114710) (lf 127555697705016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040563618382004)) (node (node (lf 47832447049751) (lf 1835104) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 9076626821371245559816) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 1153035866970128452) (lf 17248821471) (lf 17248821471)) (lf 9335178535360133824700)) (node (node (lf 1368103) (lf 7822284277342989189172) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 91268994875406) (lf 128107132035271) (lf 128107132035271)) (lf 13282196226605860028488) (lf 3178809))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 738675560435449868) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178546321) (lf 8707745990788493377558) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363537)) (node (node (lf 96216999387271) (lf 100067235512366) (lf 96216999387271) (lf 96216999387271)) (node (lf 1581241) (lf 1130512371275055172) (lf 1581241) (lf 1581241)) (node (lf 1549304248956256328) (lf 134153707094086) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 1117028513516142774)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 42336097181701) (lf 9076734907762302648328) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 9003056051943247773766) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 15637733513) (lf 109963377180726) (lf 15637733513) (lf 15637733513)) (node (lf 128656552321162) (lf 7305739393590442262542) (lf 128656552321162) (lf 128656552321162)) (lf 16712016073) (lf 3227973))) (node (node (node (lf 40133315338245) (lf 9150368766067990708240) (lf 40133315338245) (lf 40133315338245)) (node (lf 9002857885867424759972) (lf 1130511268542185492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 108862657576996) (lf 1744981) (lf 1744981)) (lf 16577880275)) (node (node (lf 1225023080250851336) (lf 136351656640566) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2056383) (lf 7674476113383164837896) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 135255903092846) (lf 2056403) (lf 2056403)) (lf 141303956300021)) (node (node (lf 1269907) (lf 7379508371979579588652) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 7674521151578461880332) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9003074085033454960744) (lf 16443547845) (lf 16443547845)) (lf 3375377)) (node (node (lf 15772016811) (lf 9150548936441364922432) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 1153052356020912142) (lf 130306155323589) (lf 130306155323589)) (lf 68726792233005) (lf 3178841)))) (node (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407054862) (lf 8560181044298291658772) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9298240007368016167084)) (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 140748495478820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 7674728331454972461094) (lf 135804116164807) (lf 135804116164807)) (lf 134706483601589)) (node (node (lf 1243022085866012676) (lf 136353133035596) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1135012671898681516) (lf 101164197019656) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338135) (lf 1153055657374416952) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675347548)) (node (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 9076734909961325903884) (lf 5436416069) (lf 5436416069)) (lf 16040911015) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1130504670667014152) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 114359276273686) (lf 53331750395921) (lf 53331750395921)) (lf 1974385)) (node (node (lf 774698310208405636) (lf 95669054717996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 136901614297269) (lf 15973179502) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510272585) (lf 108864805060676) (lf 6510272585) (lf 6510272585)) (lf 2023543)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047702584) (lf 8560172030501967134728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 9003074065242245660740) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224686305)) (node (node (lf 11745419399) (lf 109963242962996) (lf 11745419399) (lf 11745419399)) (node (lf 114912455598217) (lf 7674593210272011567118) (lf 114912455598217) (lf 114912455598217)) (lf 136904835915977) (lf 3359035))) (node (node (node (lf 10134560903) (lf 112159850332176) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 936833944040112140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823225868432) (lf 9002902903167637831702) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141303419314385)) (node (node (lf 711647915559436422) (lf 136351119769646) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 516157) (lf 1130537660177088582) (lf 516157) (lf 516157)) (node (lf 778315) (lf 129756331606096) (lf 778315) (lf 778315)) (lf 1112522164304265398)) (node (node (lf 10134659209) (lf 109961766567966) (lf 10134659209) (lf 10134659209)) (node (lf 11953940565911115702276) (lf 8781713103371979554824) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047258149) (lf 9076897071433748742214) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 15637880969) (lf 9150666024534118629430) (lf 15637880969) (lf 15637880969)) (node (lf 59928551661581) (lf 7305793436785970806798) (lf 59928551661581) (lf 59928551661581)) (lf 15906726091) (lf 3162439))) (node (node (node (lf 1188989884648439812) (lf 9150395787665754980368) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1499191) (lf 1130493676490096662) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 130852890460196) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 114908697059469) (lf 112163071557696) (lf 114908697059469) (lf 114908697059469)) (node (lf 1400987) (lf 8707502788712033533960) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 7674728341350577111096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956299961)) (node (node (lf 10551960965571011592206) (lf 7527136367765052981292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 118210990497927) (lf 108861046964236) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1153055660595642472) (lf 7449944167) (lf 7449944167)) (lf 3293461)) (node (node (lf 59926403915789) (lf 9298276011418640646208) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 91269397528596) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873101) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 9150548940839411433544) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 114359142055956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104396091621)) (node (node (lf 13490004103) (lf 7822284257551779889168) (lf 13490004103) (lf 13490004103)) (node (lf 65424633159703) (lf 1130512368188047382) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 9076689887159191650340) (lf 134704470204565) (lf 134704470204565)) (lf 66528306044981)) (node (node (lf 14026940553) (lf 138551351017536) (lf 14026940553) (lf 14026940553)) (node (lf 4362575917) (lf 8707529810309797806088) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 9076689898154307928120) (lf 6241820749) (lf 6241820749)) (lf 141303956185273)) (node (node (lf 12819095695) (lf 7822320301741961707564) (lf 12819095695) (lf 12819095695)) (node (lf 126458200121478) (lf 7674674273965792755724) (lf 126458200121478) (lf 126458200121478)) (lf 7449927751) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 136353804124246) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 8707908119275567382548) (lf 7583965261) (lf 7583965261)) (lf 1957999)) (node (node (lf 7453250302387237781643) (lf 98966650126366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 16845832248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 9076734924254977064998) (lf 135804653068439) (lf 135804653068439)) (lf 136905641205941)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309039) (lf 129751499767816) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 9002902928456405270596) (lf 778271) (lf 778271)) (lf 141304224719037)) (node (node (lf 11611185285) (lf 9150503890549486485550) (lf 11611185285) (lf 11611185285)) (node (lf 7047094345) (lf 81373390077966) (lf 7047094345) (lf 7047094345)) (lf 1908841) (lf 3522861))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1044920334828765192) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 135249997512726) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792662171728)) (node (node (lf 918828891648401540) (lf 112161729380396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622839) (lf 16846340214) (lf 16711622839) (lf 16711622839)) (node (lf 8120868937) (lf 134153572876356) (lf 8120868937) (lf 8120868937)) (lf 136905775538359)) (node (node (lf 14429642887) (lf 8855220868584682405918) (lf 14429642887) (lf 14429642887)) (node (lf 12953575609) (lf 8560181037701221892104) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 8560226107782356140102) (lf 1892581) (lf 1892581)) (lf 1157563659344281824)) (node (node (lf 127005875364007) (lf 9298276004821570879540) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 107761669537806) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175145189) (lf 3408193))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 10403037198) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 8707908120375079010326) (lf 14430150867) (lf 14430150867)) (lf 1153054011731804368)) (node (node (lf 1187857) (lf 131953475846196) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 140754334384208) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 129757942218856) (lf 2056413) (lf 2056413)) (lf 8121147497)) (node (node (lf 1220745) (lf 9150593953745941037086) (lf 1220745) (lf 1220745)) (node (lf 125908377247941) (lf 78074720927756) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 9003056057440805912656) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 127555698213000) (lf 7822338327135587500096) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912724082885) (lf 8560181040999756775438) (lf 114912724082885) (lf 114912724082885)) (lf 9224444023324234301610) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 135249863294996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091565)) (node (node (lf 1187977) (lf 8855337954478412857360) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 11007123492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 108862791794726) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 112434676557187077582389300)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 1153003977105915912) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 9076734934150581715000) (lf 15101305037) (lf 15101305037)) (lf 1153058410315186360)) (node (node (lf 1581215) (lf 9150539918246993887276) (lf 1581215) (lf 1581215)) (node (lf 57729259987013) (lf 8560172032700990390284) (lf 57729259987013) (lf 57729259987013)) (lf 6912794663) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 136355548954736) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436416017) (lf 7305649325995941199894) (lf 5436416017) (lf 5436416017)) (lf 132507192058031)) (node (node (lf 95117487743115) (lf 112160789856286) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023607) (lf 16845946950) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 107764488110136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664330421)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575599) (lf 17180983304) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8781587035567761784900) (lf 1843297) (lf 1843297)) (lf 9445872513900345131196)) (node (node (lf 99517413499013) (lf 123156980039726) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 82472901722126) (lf 114912455614661) (lf 114912455614661)) (lf 13282160193960349040712) (lf 3391797))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 140747891343368) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 9076626829067826954262) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107217)) (node (node (lf 3154255887) (lf 138550008840236) (lf 3154255887) (lf 3154255887)) (node (lf 1515701) (lf 1130512370469748792) (lf 1515701) (lf 1515701)) (node (lf 1549304248956272724) (lf 127556637229126) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 135805995245751)) (node (node (lf 118209782145171) (lf 7822230222052832739358) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231151800) (lf 8707800026287440527368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 9076734941847163109446) (lf 1990887) (lf 1990887)) (lf 1157561459784024256)) (node (node (lf 15637733541) (lf 9298023804341949300790) (lf 15637733541) (lf 15637733541)) (node (lf 15772262603) (lf 129751902421006) (lf 15772262603) (lf 15772262603)) (lf 136905372803273) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 86871082516496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859460773) (lf 10403086356) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 1153012775078117412) (lf 14430134419) (lf 14430134419)) (lf 16577896691)) (node (node (lf 44531361882121) (lf 105565330604086) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564851) (lf 76974940848136) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 130857722298476) (lf 2056415) (lf 2056415)) (lf 66528306077753)) (node (node (lf 1269787) (lf 136350046027806) (lf 1269787) (lf 1269787)) (node (lf 1026932878649892996) (lf 7674512144379207122956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443613413) (lf 9076897076931306881104) (lf 16443613413) (lf 16443613413)) (lf 3293449)) (node (node (lf 11611234443) (lf 9298113881832055013440) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 8781587005880947834894) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930637) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 131955086458956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747471) (lf 8560172037099036901396) (lf 7449747471) (lf 7449747471)) (lf 130307497500845)) (node (node (lf 1138699) (lf 112159850332176) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 1130512369127571492) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839052823) (lf 130853024677926) (lf 5839052823) (lf 5839052823)) (lf 136905641320629)) (node (node (lf 14161436819) (lf 116561923440716) (lf 14161436819) (lf 14161436819)) (node (lf 12685058221) (lf 91268592222216) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1153049060304551992) (lf 16980353229) (lf 16980353229)) (lf 2056435)) (node (node (lf 1843393) (lf 9150666019036560490540) (lf 1843393) (lf 1843393)) (node (lf 7047028807) (lf 8560226075896518934540) (lf 7047028807) (lf 7047028807)) (lf 15638257831) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 1130493675550572552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 101165136543766) (lf 53331750395977) (lf 53331750395977)) (lf 131957436268718)) (node (node (lf 112709673787525) (lf 136350046027806) (lf 112709673787525) (lf 112709673787525)) (node (lf 106115288719541) (lf 16846225512) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272597) (lf 130854232637496) (lf 6510272597) (lf 6510272597)) (lf 9150688575524852891828)) (node (node (lf 10256777044238822162438) (lf 136355548954736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144030826654) (lf 1153022668803866632) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305041) (lf 8707908145663846449220) (lf 15101305041) (lf 15101305041)) (lf 141304224751857)) (node (node (lf 1324114368627269638) (lf 9150449850652492824628) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912455614601) (lf 6789149494732342476814) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803303) (lf 3211577))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 10403020812) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353681) (lf 1153029266813255702) (lf 132506252353681) (lf 132506252353681)) (lf 141303419347177)) (node (node (lf 96217938911371) (lf 109962840309806) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711688377) (lf 1044942876092203076) (lf 16711688377) (lf 16711688377)) (node (lf 778333) (lf 135253218738246) (lf 778333) (lf 778333)) (lf 1117028513516011702)) (node (node (lf 118209782145159) (lf 7822239229252087496734) (lf 118209782145159) (lf 118209782145159)) (node (lf 11953868503918762827780) (lf 1153035862943596552) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315726437) (lf 9076843028238220197958) (lf 7315726437) (lf 7315726437)) (lf 3195139)) (node (node (lf 12416491657) (lf 9150539923744552026166) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 7674674275065304383502) (lf 1679437) (lf 1679437)) (lf 9150666052579048063176) (lf 3260741))) (node (node (node (lf 1188959098322862084) (lf 95667175669776) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9002857885867424759956) (lf 1130512368053829652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 114360215797796) (lf 7852433477) (lf 7852433477)) (lf 16577880243)) (node (node (lf 1225023080250834952) (lf 138550679928886) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1466539) (lf 78074452492296) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 17181818990) (lf 1728667) (lf 1728667)) (lf 136905775554793)) (node (node (lf 1269899) (lf 9297969755648862617644) (lf 1269899) (lf 1269899)) (node (lf 5839069255) (lf 90169349013516) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 1153051262549065832) (lf 16443547813) (lf 16443547813)) (lf 3457297)) (node (node (lf 15771984011) (lf 9298122889031309770816) (lf 15771984011) (lf 15771984011)) (node (lf 114912724033677) (lf 9076897040647423164430) (lf 114912724033677) (lf 114912724033677)) (lf 110016824881924623630630988) (lf 3211609)))) (node (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 9150593983432754987092) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407022094) (lf 1153030366190682132) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 8855504637150434525356)) (node (node (lf 13624254603) (lf 131951059927056) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 11141341222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 8707745999584586399782) (lf 118211661586583) (lf 118211661586583)) (lf 139104933028069)) (node (node (lf 1243039678052057092) (lf 138552156323916) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564735) (lf 107761266884616) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1153056756886061112) (lf 794719) (lf 794719)) (lf 14020088513050675216444)) (node (node (lf 1315079681447600132) (lf 138550008840236) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729796874309) (lf 1153035863212032012) (lf 57729796874309) (lf 57729796874309)) (lf 16577781959) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 882790748243132424) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 127553416003606) (lf 62127843418129) (lf 62127843418129)) (lf 62129856946281)) (node (node (lf 918813498284261508) (lf 98967589650476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953526455) (lf 16846274670) (lf 12953526455) (lf 12953526455)) (node (lf 8120967255) (lf 114362363281476) (lf 8120967255) (lf 8120967255)) (lf 66528440377399)) (node (node (lf 10671546503) (lf 2031736) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 8707745983091911983112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1153051260133146692) (lf 843877) (lf 843877)) (lf 141304224686273)) (node (node (lf 15503581351) (lf 8265096207105371308084) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 8560036925811680657422) (lf 128106595131529) (lf 128106595131529)) (lf 16712016103) (lf 3391803))) (node (node (node (lf 11208302727) (lf 116557896908816) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025196665124454420) (lf 1044920335097200652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069898653840) (lf 1153030366324899862) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 9445818464107210014928)) (node (node (lf 783705509597364358) (lf 138550143057966) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 499755) (lf 1130538759688732742) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 130855843250256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 12416376981) (lf 9298077834343338311710) (lf 12416376981) (lf 12416376981)) (node (lf 117111747322053) (lf 9003074032256896827400) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1153055658313941062) (lf 7315693605) (lf 7315693605)) (lf 3318163)) (node (node (lf 101166211170440) (lf 136351656640566) (lf 101166211170440) (lf 101166211170440)) (node (lf 100344237589254090412032012) (lf 7674728318260832927758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726059) (lf 3211591))) (node (node (node (lf 1188989885118226438) (lf 9297969740255699828752) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 31339772796967) (lf 10403102742) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 134151425392676) (lf 134704470319301) (lf 134704470319301)) (lf 68727597867123)) (node (node (lf 9731956873) (lf 116561118134336) (lf 9731956873) (lf 9731956873)) (node (lf 2056363) (lf 9076437670186895654920) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 9002893914660080746552) (lf 1810525) (lf 1810525)) (lf 136905775456441)) (node (node (lf 10551960982613777399830) (lf 7896071249239915102252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 126458200129735) (lf 114358605185036) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986815079) (lf 1153056760107286632) (lf 7986815079) (lf 7986815079)) (lf 3162391)) (node (node (lf 11068532865973856059428) (lf 136352327729216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960629957) (lf 7674593213570546450452) (lf 130306960629957) (lf 130306960629957)) (lf 132507057873069) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 9298122893429356281928) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 127553281785876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823949)) (node (node (lf 9731907717) (lf 105562780467216) (lf 9731907717) (lf 9731907717)) (node (lf 93694038668630720082395158) (lf 936833944711200790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 1153030367264423972) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528305913909)) (node (node (lf 936828446616682632) (lf 1572928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389140541) (lf 1153002877594271752) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1153030368606601272) (lf 8389369941) (lf 8389369941)) (lf 1153058410315284712)) (node (node (lf 14966579343) (lf 9298059827641410191404) (lf 14966579343) (lf 14966579343)) (node (lf 1646665) (lf 1153022669072302092) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 105015105872015) (lf 131956428636256) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 1153049057888632852) (lf 5436448785) (lf 5436448785)) (lf 7584210991)) (node (node (lf 1155085) (lf 100066161770526) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 13154607172) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1153035864956862502) (lf 135804116066455) (lf 135804116066455)) (lf 136905641074869)) (node (node (lf 12147925125) (lf 1736788) (lf 12147925125) (lf 12147925125)) (node (lf 4228309023) (lf 130851011411976) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 1153030369411907652) (lf 15101321431) (lf 15101321431)) (lf 141304224653501)) (node (node (lf 15369347237) (lf 8855392014166615818286) (lf 15369347237) (lf 15369347237)) (node (lf 5436416009) (lf 7305577264003856629774) (lf 5436416009) (lf 5436416009)) (lf 66528037642313) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 1130533257969762312) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 17181098006) (lf 123709085556937) (lf 123709085556937)) (lf 1657386792527921232)) (node (node (lf 1171471) (lf 116559775957036) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 2097307) (lf 16711622839) (lf 16711622839)) (node (lf 8120967241) (lf 135253084520516) (lf 8120967241) (lf 8120967241)) (lf 136905775440087)) (node (node (lf 14429905047) (lf 9150368773764572102686) (lf 14429905047) (lf 14429905047)) (node (lf 17248559295) (lf 8707754990291166740488) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 8707800060372300988486) (lf 1925349) (lf 1925349)) (lf 1157563659344281792)) (node (node (lf 1035927981531652230) (lf 7896071254737473241142) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747592) (lf 108861181181966) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136904835899593) (lf 3440961))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 16845488142) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 9076843001849941131286) (lf 16309199059) (lf 16309199059)) (lf 1153054011597586640)) (node (node (lf 9346855575561) (lf 136351522422836) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548459) (lf 1130533264412213352) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 130857453863016) (lf 1810587) (lf 1810587)) (lf 66528440295481)) (node (node (lf 1515669) (lf 9150666011339979096094) (lf 1515669) (lf 1515669)) (node (lf 117111747289221) (lf 6789041407241773760524) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 9076843033735778336848) (lf 16443580645) (lf 16443580645)) (lf 3178761)) (node (node (lf 127555698196616) (lf 8855355995265201438784) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306155323595) (lf 8781541969884674048014) (lf 130306155323595) (lf 130306155323595)) (lf 1941613) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 9298113888429124780108) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376005703) (lf 17181081620) (lf 6376005703) (lf 6376005703)) (lf 132507057627309)) (node (node (lf 13490069641) (lf 9150485859658302554128) (lf 13490069641) (lf 13490069641)) (node (lf 135802102669463) (lf 16845668388) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 114360350015526) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 90169080578056) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 1153035866164822072) (lf 16980386013) (lf 16980386013)) (lf 1153058410180968632)) (node (node (lf 1843359) (lf 9298113870836938735660) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 7674737324360576057356) (lf 40136939708425) (lf 40136939708425)) (lf 16040927463) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 1269883) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096337) (lf 9076536757075279380502) (lf 7584096337) (lf 7584096337)) (lf 131957436268774)) (node (node (lf 112709673787531) (lf 116558836432926) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524816023605) (lf 13959913552) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 108863999754296) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9298276040563618513108)) (node (node (lf 954862087049461892) (lf 1753174) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292335) (lf 7231952413996934955016) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 9002947964452679057476) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345000124)) (node (node (lf 125906229502117) (lf 136351119769646) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 7674521152677973508110) (lf 128106595147973) (lf 128106595147973)) (lf 13282196222757368004680) (lf 3408183))) (node (node (node (lf 1543626759) (lf 94567664025616) (lf 1543626759) (lf 1543626759)) (node (lf 29140480991253) (lf 698136016963354636) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 7305793441184017317910) (lf 132505178579089) (lf 132505178579089)) (lf 141303419363561)) (node (node (lf 3154370575) (lf 1409068) (lf 3154370575) (lf 3154370575)) (node (lf 16711622837) (lf 1130537659237564472) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248285167688) (lf 129755660517446) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 135805189939383)) (node (node (lf 100615985488007) (lf 9150395795362336374814) (lf 100615985488007) (lf 100615985488007)) (node (lf 1613893) (lf 8781587002582412951560) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1153035867104346182) (lf 1990891) (lf 1990891)) (lf 9482761497348356702400)) (node (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 13758980235) (lf 135249460641806) (lf 13758980235) (lf 13758980235)) (lf 16712081641) (lf 3547567))) (node (node (node (lf 1122313) (lf 9150359758868735950864) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 16845537300) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 101166076067876) (lf 16309182611) (lf 16309182611)) (lf 16443662547)) (node (node (lf 10035389073414974177288) (lf 116560447045686) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564843) (lf 6789032397843495747592) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 135255768875116) (lf 1826971) (lf 1826971)) (lf 8121131065)) (node (node (lf 253979) (lf 138549069316126) (lf 253979) (lf 253979)) (node (lf 1026937276696404100) (lf 82472767504396) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676933) (lf 1153055658985029712) (lf 15906676933) (lf 15906676933)) (lf 3326217)) (node (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 9076734911060837531662) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930605) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674252) (lf 136353133035596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449665551) (lf 1153029266679037972) (lf 7449665551) (lf 7449665551)) (lf 139104127393965)) (node (node (lf 1006739467) (lf 9150539902853831098384) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 1130537657895387172) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667543) (lf 17181229094) (lf 7986667543) (lf 7986667543)) (lf 139104664576213)) (node (node (lf 7748434236364146507923) (lf 117661435084876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 8707610875103090622472) (lf 16980091061) (lf 16980091061)) (node (lf 1135030266232471756) (lf 1153052358839484472) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 2056427)) (node (node (lf 123158188507280) (lf 131952938975276) (lf 123158188507280) (lf 123158188507280)) (node (lf 4899528713) (lf 8707800028486463782924) (lf 4899528713) (lf 4899528713)) (lf 16577847527) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3277175) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 10402988040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 107762206408726) (lf 62127843418185) (lf 62127843418185)) (lf 131957436235950)) (node (node (lf 112711552868493) (lf 138549069316126) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 15838961772) (lf 12416639157) (lf 12416639157)) (node (lf 5839167561) (lf 135252279214136) (lf 5839167561) (lf 5839167561)) (lf 9298262528114529304756)) (node (node (lf 10671546515) (lf 138554572243056) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 7305793433487435923464) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 9003056050843736145988) (lf 17248821469) (lf 17248821469)) (lf 141304224751841)) (node (node (lf 1324114369164140550) (lf 9298023803242437673012) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128106595147913) (lf 7231871352502177021966) (lf 128106595147913) (lf 128106595147913)) (lf 132506789404873) (lf 3277113))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 16845471756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 7674737329858134196246) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856721)) (node (node (lf 96217938911367) (lf 116559910174766) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711688377) (lf 1130533261996294212) (lf 16711688377) (lf 16711688377)) (node (lf 761931) (lf 17181491270) (lf 761931) (lf 761931)) (lf 9150697582724241866934)) (node (node (lf 7896026205551422750854) (lf 7896026205547059920926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940561512800755716) (lf 8707908112678497615880) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852597349) (lf 1153049061244076102) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 15637880997) (lf 9150548930943806783542) (lf 15637880997) (lf 15637880997)) (node (lf 44535388872717) (lf 9002839848374808018958) (lf 44535388872717) (lf 44535388872717)) (lf 7449976939) (lf 3293509))) (node (node (node (lf 9740205138888510980100) (lf 7527082309176361648144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002839869819446395028) (lf 1130537656821645332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 127554355527716) (lf 5704818709) (lf 5704818709)) (lf 16309182643)) (node (node (lf 79724190736521) (lf 1490998) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466523) (lf 6789041405042750504968) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 17181868148) (lf 2056395) (lf 2056395)) (lf 136905775554745)) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858438) (lf 91268860657676) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15369543845) (lf 1153052362060709992) (lf 15369543845) (lf 15369543845)) (lf 3195157)) (node (node (lf 1053937981860438154) (lf 9150666030031676768320) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306960662733) (lf 82473304375316) (lf 130306960662733) (lf 130306960662733)) (lf 110016382146554406048989228) (lf 3277145)))) (node (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 9298167936022699835476) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1712209) (lf 8560226080294565445652) (lf 1712209) (lf 1712209)) (lf 9298240007368015970476)) (node (node (lf 11476787339) (lf 9298275985030361579536) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 16845684774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1153029267886997542) (lf 135804116164759) (lf 135804116164759)) (lf 139104933028053)) (node (node (lf 10182981059645083369476) (lf 1671244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592311) (lf 108860778528776) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 7674737355146901635140) (lf 6510338079) (lf 6510338079)) (lf 14020088513050138345532)) (node (node (lf 1315106069726666756) (lf 7822230230848925761582) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7047028805) (lf 9003056020057410568204) (lf 7047028805) (lf 7047028805)) (lf 16577781927) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 1130511267736879112) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 129752439291926) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 7527046280383705464964) (lf 100067101294636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526455) (lf 16375832692) (lf 12953526455) (lf 12953526455)) (node (lf 8120885321) (lf 127556503011396) (lf 8120885321) (lf 8120885321)) (lf 66528440148023)) (node (node (lf 12282224791) (lf 2064508) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028284) (lf 9002893888271801679880) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 1153052359644790852) (lf 942181) (lf 942181)) (lf 141303956250849)) (node (node (lf 12282290311) (lf 9150539922645040398388) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035209) (lf 8781397854696597929998) (lf 128107132035209) (lf 128107132035209)) (lf 15638257865) (lf 3506491))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 140747891376140) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898621072) (lf 8560226081394077073430) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1153054011731837160)) (node (node (lf 783713206245908618) (lf 1425454) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516139) (lf 1044949473161969744) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 134154378182736) (lf 1827037) (lf 1827037)) (lf 66528440393833)) (node (node (lf 1237129) (lf 112160789856286) (lf 1237129) (lf 1237129)) (node (lf 112713432342661) (lf 1153051256106614792) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1153056757825585222) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 127555698213028) (lf 7896107289032050409536) (lf 127555698213028) (lf 127555698213028)) (node (lf 100344827885064449117683724) (lf 8560172033800502018062) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943819) (lf 3260743))) (node (node (node (lf 1188989885118226436) (lf 7822239221555506102288) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 31339772698647) (lf 16845553686) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 135250937036836) (lf 117112149942421) (lf 117112149942421)) (lf 66528306159669)) (node (node (lf 114908697059465) (lf 117660629778496) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056347) (lf 1152999579059339272) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1153029269094957112) (lf 6510321749) (lf 6510321749)) (lf 141303956283625)) (node (node (lf 10551960982613777399822) (lf 8855301941074556616748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117661167575174) (lf 134149814779916) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274567) (lf 1153055660998295662) (lf 7047274567) (lf 7047274567)) (lf 3277079)) (node (node (lf 11068532857727317475340) (lf 138551351017536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 101165002326036) (lf 121509793800333) (lf 121509793800333)) (lf 139104127639757) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 117661166649416) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 129752305074196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057823917)) (node (node (lf 1122437) (lf 7527172381168909221904) (lf 1122437) (lf 1122437)) (node (lf 93696104730989123407855654) (lf 1071941933532561430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 101166210285606) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727329169461)) (node (node (lf 1204243) (lf 112163608428616) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 82472499068936) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 8560226100085774745656) (lf 8389369933) (lf 8389369933)) (lf 1153058410315284664)) (node (node (lf 8191210140077751713934) (lf 109962706092076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 7305793435686459179020) (lf 44535120453701) (lf 44535120453701)) (lf 7986798663) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746023) (lf 9298276029010826690656) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223433) (lf 1153055654958497812) (lf 6510223433) (lf 6510223433)) (lf 13503521126143666995246)) (node (node (lf 42334217707533) (lf 105563719991326) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558581) (lf 16845930564) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 8707908129171172032550) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664461525)) (node (node (lf 14295408773) (lf 131955757547606) (lf 14295408773) (lf 14295408773)) (node (lf 4228243487) (lf 134149546344456) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 8560226106682844512324) (lf 14967038111) (lf 14967038111)) (lf 139104664527037)) (node (node (lf 12148056197) (lf 9150539919346505515054) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 7674512145478718750734) (lf 57729796874249) (lf 57729796874249)) (lf 108807751488355205487820872) (lf 3506479))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 16308920467) (lf 1130537656016338952) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 7305739397988488773654) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107241)) (node (node (lf 25840603766799) (lf 131952938975276) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526453) (lf 2097403) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449786155080) (lf 17181474884) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 136905775440055)) (node (node (lf 100615985488019) (lf 9297942726354516951070) (lf 100615985488019) (lf 100615985488019)) (node (lf 17248559293) (lf 1153030365385375752) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 8781587036667273412678) (lf 1990885) (lf 1990885)) (lf 1157563659344150720)) (node (node (lf 12416508069) (lf 8855301946572114755638) (lf 12416508069) (lf 12416508069)) (node (lf 1044949476249731208) (lf 114358739402766) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16712016101) (lf 3473729))) (node (node (node (lf 13355901063) (lf 1179664) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 936833944174329870) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 9076897045045469675542) (lf 14295916691) (lf 14295916691)) (lf 1990771)) (node (node (lf 44531361898509) (lf 138550545711156) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548443) (lf 1130537662727225452) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 135255500439656) (lf 1827027) (lf 1827027)) (lf 8121147449)) (node (node (lf 1515657) (lf 131951999451166) (lf 1515657) (lf 1515657)) (node (lf 1026937276964864197) (lf 7231763265011608305676) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241477) (lf 1153049061915164752) (lf 15638241477) (lf 15638241477)) (lf 3211529)) (node (node (lf 3154485291) (lf 9298077853035035983936) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 9076689875064563744782) (lf 114912724082829) (lf 114912724082829)) (lf 68726792478797) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 116561923440716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747527) (lf 7674674278363839266836) (lf 7449747527) (lf 7449747527)) (lf 139104127590605)) (node (node (lf 13490069641) (lf 8855355968876922372112) (lf 13490069641) (lf 13490069641)) (node (lf 100617327796375) (lf 1130504672546062372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 127554489745446) (lf 1761367) (lf 1761367)) (lf 139104933028083)) (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 8707601867903835865096) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 9003056044246666379320) (lf 14832804045) (lf 14832804045)) (lf 1024123)) (node (node (lf 1581201) (lf 116559775957036) (lf 1581201) (lf 1581201)) (node (lf 5436416071) (lf 8560181039900245147660) (lf 5436416071) (lf 5436416071)) (lf 16577798375) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3162487) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 698134917183275016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223377) (lf 91269531746326) (lf 6510223377) (lf 6510223377)) (lf 1080995317913796782)) (node (node (lf 112711552835723) (lf 117658348077086) (lf 112711552835723) (lf 112711552835723)) (node (lf 1405189058262908980) (lf 16846028880) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1108007568553853078) (lf 114361557975096) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298276040563618513076)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 7674674271766769500168) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 9076734940747651481668) (lf 15101321425) (lf 15101321425)) (lf 9445872513899808129212)) (node (node (lf 1026919682631049348) (lf 7896026217641687826484) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 110514274869385) (lf 90169483231246) (lf 110514274869385) (lf 110514274869385)) (lf 13282196226605860044872) (lf 3424567))) (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 698140415009931276) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 8560172038198548529174) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 96216999387275) (lf 98967723868206) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622837) (lf 1130538758749208632) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248956272712) (lf 130855172161606) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 1117028513516142806)) (node (node (lf 118208171532423) (lf 9297969747952281223198) (lf 118208171532423) (lf 118208171532423)) (node (lf 46734412161093) (lf 9002947931467330224136) (lf 46734412161093) (lf 46734412161093)) (node (lf 133056612319460) (lf 8781695123058330501190) (lf 133056612319460) (lf 133056612319460)) (lf 3162371)) (node (node (lf 15637880999) (lf 9150485880549023481910) (lf 15637880999) (lf 15637880999)) (node (lf 15772246155) (lf 17181032462) (lf 15772246155) (lf 15772246155)) (lf 16175145161) (lf 3195205))) (node (node (node (lf 40133315338247) (lf 94567664025616) (lf 40133315338247) (lf 40133315338247)) (node (lf 6936804533563976614036) (lf 1130504671472320532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771796639890) (lf 107763145932836) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16443662515)) (node (node (lf 1225023080250851340) (lf 131953610063926) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564827) (lf 7305541231908302716936) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 17181802604) (lf 1728715) (lf 1728715)) (lf 8121032761)) (node (node (lf 1302683) (lf 7084360466799689891884) (lf 1302683) (lf 1302683)) (node (lf 1026937276964839556) (lf 7305586270103599759372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676901) (lf 1153056758496673872) (lf 15906676901) (lf 15906676901)) (lf 3244301)) (node (node (lf 11745452171) (lf 8855401031261475225664) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 1153035863346249742) (lf 121510062301381) (lf 121510062301381)) (lf 62129722466349) (lf 3539279)))) (node (node (node (node (lf 80273610948740) (lf 3309929) (lf 80273610948740) (lf 80273610948740)) (node (lf 1062952877763625100) (lf 138552156323916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588385046542) (lf 7674737328758622568468) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 9298240007368016167116)) (node (node (lf 9597722763) (lf 9298113855443775946768) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1130538757407031332) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7674674288259443916838) (lf 65426780905495) (lf 65426780905495)) (lf 139104664576181)) (node (node (lf 1220629) (lf 131955086458956) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 1153012773199069192) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9076897063737167347768) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 1351717) (lf 9298276000423524368428) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9002947933666353479692) (lf 57729259986953) (lf 57729259986953)) (lf 16040911047) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 16845438984) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 108861718052886) (lf 62128917192781) (lf 62128917192781)) (lf 131407344877742)) (node (node (lf 112711552835717) (lf 1294366) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639157) (lf 16846258284) (lf 12416639157) (lf 12416639157)) (node (lf 8120885333) (lf 17181376568) (lf 8120885333) (lf 8120885333)) (lf 9298276040562678857908)) (node (node (lf 12282159251) (lf 1966192) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 7674728314962298044424) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 1153049061109858372) (lf 17248821457) (lf 17248821457)) (lf 141304224751809)) (node (node (lf 12282355879) (lf 7896107282434980642868) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035269) (lf 7305658328797149446158) (lf 128107132035269) (lf 128107132035269)) (lf 16175145191) (lf 3309881))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 891797947766325260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229187940496) (lf 8560181045397803286550) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141303419347153)) (node (node (lf 6420178585566483398790) (lf 131953073193006) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2039993) (lf 140754334285892) (lf 2039993) (lf 2039993)) (node (lf 1007709) (lf 127557308317776) (lf 1007709) (lf 1007709)) (lf 1117028512710705334)) (node (node (lf 1237141) (lf 100066161770526) (lf 1237141) (lf 1237141)) (node (lf 11953940565910847266820) (lf 1153049057083326472) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047258181) (lf 1153051260267364422) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 15637717129) (lf 9150593966940080570422) (lf 15637717129) (lf 15637717129)) (node (lf 59928820162573) (lf 9076626824669780443150) (lf 59928820162573) (lf 59928820162573)) (lf 16040960235) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 7822230214356251344912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002857885867424645268) (lf 1130538756333289492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433429) (lf 129753378816036) (lf 7852433429) (lf 7852433429)) (lf 9224480056519836713138)) (node (node (lf 9731956877) (lf 109964048269376) (lf 9731956877) (lf 9731956877)) (node (lf 2056371) (lf 7674485120582419595272) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 7305793459875714990136) (lf 1663131) (lf 1663131)) (lf 141303956300009)) (node (node (lf 10551816850382935736334) (lf 7379562415175108132908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023060679) (lf 107761535320076) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 9076897090125446414440) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 90169885884436) (lf 121510062301325) (lf 121510062301325)) (lf 139104396091627) (lf 3293529)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 131955623329876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436448841) (lf 9002947938064399990804) (lf 5436448841) (lf 5436448841)) (lf 9298226494919463764140)) (node (node (lf 13624270987) (lf 136349106503696) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 1130512369261789222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1153030367398641702) (lf 135804653068487) (lf 135804653068487)) (lf 139104933028021)) (node (node (lf 12147925139) (lf 131955623329876) (lf 12147925139) (lf 12147925139)) (node (lf 4362592303) (lf 114358336749576) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 8560181070686570725444) (lf 778327) (lf 778327)) (lf 141304224719085)) (node (node (lf 1315106070263537668) (lf 7896026214343152943150) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4899512329) (lf 1153049057351761932) (lf 4899512329) (lf 4899512329)) (lf 15503777959) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 1130512367248523272) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 130851950936086) (lf 53331750363153) (lf 53331750363153)) (lf 62129856913489)) (node (node (lf 918828891648401546) (lf 105564659515436) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 136902151184567) (lf 16846323828) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256201) (lf 129755526299716) (lf 6510256201) (lf 6510256201)) (lf 113038991888536552793096246)) (node (node (lf 14429708439) (lf 7527046288075924013086) (lf 14429708439) (lf 14429708439)) (node (lf 175926223028280) (lf 1153029265873731592) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 1153055658179723332) (lf 942183) (lf 942183)) (lf 141303956250817)) (node (node (lf 15503646887) (lf 9150593965840568942644) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747652) (lf 9076545759876487626766) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 136905372803301) (lf 3350935))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 747682759824424974) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609772716176) (lf 9076734915458884042774) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1085498367919587536)) (node (node (lf 783713206245908614) (lf 109963242962996) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 94905178124558540946620442) (lf 1130537660848177232) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 135253889826896) (lf 1810643) (lf 1810643)) (lf 8121147509)) (node (node (lf 1515671) (lf 9150539910550412492830) (lf 1515671) (lf 1515671)) (node (lf 125908377215173) (lf 1153052355618258952) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 8707908152260916215888) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 127554490237064) (lf 9150485886046581620800) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827939109294114947084) (lf 1153029266276384782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943787) (lf 3293511))) (node (node (node (lf 9731907719) (lf 8855256889685120040976) (lf 9731907719) (lf 9731907719)) (node (lf 65424767508519) (lf 1130504671606538262) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 17181212708) (lf 134705007206597) (lf 134705007206597)) (lf 68727597867093)) (node (node (lf 14026940559) (lf 131954281152576) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150015983770) (lf 81372987424776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 7674737348549831868472) (lf 6510321741) (lf 6510321741)) (lf 141303956283577)) (node (node (lf 10671546511) (lf 9150449846254446313516) (lf 10671546511) (lf 10671546511)) (node (lf 126457260597382) (lf 135249326424076) (lf 126457260597382) (lf 126457260597382)) (node (lf 7047274535) (lf 1153056760912593012) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 11068532865973856059404) (lf 8855355999663247949896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 107762072190996) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639725) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p28225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c416481d800a01bc071881c977b16b40cf8bbb9766204a40ec0430b3e011440e8bc3176f0eac1bf4ba58aea00fc1b5481d82be010c2cf8219008a05fc1148e0f1baa1dbc1bf838307561284252849b154e32ac6608cbd198a13e437785330c4e32fc1fa845b0cae331a313c5810aa618ec2ea85ad10221d4440e86268fab1ff43ea4ba18b2e0e0a002c00504f203ac02380490096010c5d08ba518aa37cc6184ba581d6012c0ab815f199203ac03780e3009201140218df317722fec64b817f01ae00540aa848f094a1fb43738ca29743001413c804700962e8461b8279000a2e840238049008637cc6174ba181c6055c0af8ba11bde2e923f6c475000e00043f64bb3907a1e2a5d2c06f0092012c0228043176e2e945e881c508ea16642c98be501522f8a5d0c0431be601bc0718049008a010c0008dd51bde2e845d98bbb08ea155c37780a906ae2ef43e785970eaa0e0c3f9848f099937be0bf80dc9bc319ac36a4dd58762365e2c8837e975b043417f48338aae001c00084751baa0d5a3c8c5790aae00046f785ad014e20640ce875d8eba1e42051c173014505de23a80a98002155c2bc86ef10650016002876302ee038c0c6845b0c72115c19880eb00de011c024804b008a010c00080a9186e30bc5d583b1045230ec61f85570af216ac40987550f161f3c1aa835707b2029c23a8473187a06745fa8c41185200ec2b5826d035e0824705476381d601bc3b149bd8aae20ce2d68db906ad1fb6266811b8fe620f43ba811a8ec70d340238049009601b40218001199230e4646815702be167c6018caf06fe0e0c23a83c7091e12940e58cdf18e61b9c2b084cd1b820d5a0bbc00500de038c023804900960114021817708ae381c29b85330a5e055c0af8cd500860df41bf85910ead05de0718177008e1d8c0ca853718891f4e40a87d1903e1fd23bbc66f04911d8e13c804b02ae057c70985370a6614bc66a806f01c60124022804307621d5c0aa8383002a167c06c8bb08eaf010c0718e0f091e126c3ab84f90ede1d8a3abca6d0eae2aca3b7c09f01b11d8e5d18bc90eaf11d43ab475f84a626f23abc557000e00041ab87cf0fa61d543ac87f30eee133408d86ef17f900160bb80eb008e01240258045008600143ab80a918711d5e02380490096011402187570152381a3abc3d3088e063403780470092012c0228043000202a461b8c2f17560ec41148c3b187e155c6f783550db61bbc37487d518663104622875b038e1d343c78c290e3e06740fc8c3c815305fc09f8bc51bea2ec2002c3d302ee0d34075806f01c60294023804500860014708852b0a1602a420184ef079a03645d6815702be2e9c2438bd308ea23ec1558de08153111447b83031b2d00161e980eb00de038c05280050002384c05488330ede1d5c3e883550aae142c1e9834d008e0114021875f1c1e1d8c3f685370a5e230470b81e907ca38546d14e178092012c0218cd506fe0df42cf849b153a13e270ac04b00860b8466a837f0b2e167c1174e1382ee384607181948fdb011c024804b00861d7c61b8c2f1c0a011c3f68e110762055c61d4e118fda0ec423a8c049c1f36dc5314e0385fe13e4289850f0e861c24700c25f0ae619bc35a4df18346005a6edc01502a91dfe700877e9baf37743c14dd39bb61dfa3f6c34d008e0124025806d000e000461b8c8b02ae30041e184750236072c3bb8c710eb215843c6819c8e331c3c38c41778316374c07581768ec737c42228e028ebf001c0008c3902ae375c6014177808a011c0c988b702da05dc3bf87830ec61d7c3ff87ed00960114498851b082e13542964e0d8bae18b2705c1e902de05fc0698c39186e30bc53e845b002e167c17f85fb048e153a704c6e30af636ea703cc37185e38162cf837e9c072f1c1e680d89c0321243ff4dff8242049c00b4dfd83d208ca419c005000202a441983529bf7143c2434df98b360e0a6fbcdd90a5937d62cf83829be7167c0e24df18a16111420148338fa220cc3b74def8af236ea3f4c8490fd137b640f87769bd719ac3564de98a16100a6f3cdc10991379628683151bc71c443974de1800213446e083529bbf20f43e74ddd8ebe1fb23cfc8430f3d376e3b187ff0a59376642088009baf11d41a98dd58fa61d643bb811a9ba70c9418e8dd1916e373e0c589049b9b00042b083551b97067c6e4c7d50ffa1e3a6e3c30f1b4537162e883c69b8700041a984cd1b831f3c41e87f29b7f07a46cd4dbd85a617443854dbb8002155c1aa85ad1b731f3c41e88129b6f05bc0b980d89b6b1a04184871a9b6707a41174db18b1e174a6d7c1e90c2636b60d282109b57150c3684da98a9615343164da78a8615143164da58b2a1b42412c75f1049368e0f482149b430f3427c4d9f8e220c5c30a87309b3b1d7c3b980ee9b370684189820e9b331f0c3d5c8430f55365e42b88a91b2b03242918d8a9b2707a418982fe9b2321043e14d8f8ae20db23e5c7890c6b20ec3c946338c66152431a40dd81ba004406f43398f820ce23b0c7610f951ea63b087a890171d4440585408f4b21243d2410b8216005a6c6c4630911208e0d381e08c87190c38e88231083210c4204d8b82da0c8419e817d1b131f046c3c8490efd1e1640387849b0b0c4c1084d83885a0d0628d852c867f0d0416c833e9b0305b428e832102f5) (q (ReplayFast.packedGroup 6 0x26f635386950a9d25c618585f10e3920ce18285010a3220be29687ed867a0f8640288070f910f761ee84d507c11f4e38885110d3a1cc2397c5130e5d1ed6388872d0e5e19ac2b5854e8f2300f41b44779895612a42cd837e8eab0054009852701b11d4e00487550ea51d6e2ee83d0817b026c1f380bc8eb3019c2528df88a7b129429e447f8ace0d9a037c55903390016023804b000a30dc00280eb008e01bc61c40df8eb61de2037c005008e01246178005008e0114021847f00de2eac61f8dd5045230ec3c88df280df11fc2cf8005008e0124025804500862eac7038c3f1baa0e0c1d58229186a37cc1608005008e01bc24787ed17ea01145d5804301c608a406d809d002a003406f8185030601b40f2848f14fa29ec3ac829105fe18cc134864b025a30f423883d91b851d6614e84ab047a118c096447f8b3e001407180470092012c02280431756381c6ea8383075630ec2478c3508fe37cc06d800d002a1d643c8c6ef0dc630cc1458c428eb30014023806f187620cc5fa8579137a1e442388473185231043abc26d025911fe0028047008a2eac0378221044a11fc3778c33106605945fa447f8af229f453d8dbb137a1e443f683d908e630a45fa8c3d188200ec136856b035e06dc10482ff015304343bb400581d6012c0548cc9015201240258005191511ee23d847f09f11d462958194800b02a40258045000a2f1229ec2971bc1001602580a9000a2aac554804301c605fc2518def01b2089400a8155051e0bfc071853d032a14dc66a453d868e3352002c0050db602a403780e30096055c0af8c01195a1bbc3768ccb19aa33442c985370cb215942e981cb076e31c465c824f1b9a0f4c22d44a3813a088406b4005891e02a4002806f01c6012c0ab815f028a30043f68cb91bde0884114804b15562aa40bf804301b21dbc00684a3076e2ec44e7852f0b9a1172251c04b199e32b4600806d19961f4c6388575199e332c2bc8cad15562aa424781bb12e2298429784a319a61d5c3d887b50ea21d6441788150d7e14f42d6497188d2118c2a7897106dd2ede00a80d8937b00044de49d9848a0bfa416c50f080d05de35287088153057c0ab817701d601bc0718049008a010c6468c8717f220b423a8dd5191e1bbc05487ed1926123c5d0481d860a0cf23fac7f51a0e1b8c68547f58dde1b9c6b2476397661eca0bbc59f103a05da158c315062e06ba0bbc17701d61d8c65d8045178e167c002806f01c601b40218df3045208841128be502be079401f815f195e335c3778cdb0af205fc5568aaf07061dbc24784a1094a126c27c82b10c72197c2d78bfb0e43205423884cd8eb21fd426642b1955e2ab427c8ce10a6a32bc66b86ef13b20b8c158874b0e921c8438442b1807e15d419a819306960ac470187b706de1d6c23887f7099927662ba8caf19ae1bbc66d8aad155e0bfc5e88cd90bc618ec2a789d90cee1c2c39083470a6a1d223b1c1770ec520760218581828a0e0a1fac919014e23220bbc0e3008a010c0bb8a6514c60fd47058bc287eb01140bb859f00de010c6ea83831792123c2528bcd0dc6055c3f68ba282ef167c002806f01c60114021817f1bde1dbc707837f070608a41d584a1094a126c0bb8cc519822a9c27c85331baa32f4371858102fe057c65583f508b618e42d788150eb21ed43abc2b10c4f0cd40ca43f58a660fd465f81950c760cd42d782b1102a207c3da41778086167c1c180e31bde08a40bf84a50942123c0218dd500de01140ab815f0eae14cc31381771966302467886e50fd9189e6028cb119ce1b9c3f6417781c605dc70486e307a60f643f6845b180e195c6064177996a05dc605400581d6011c02580050c4e30dc0238c39008e012461780470086167c5db8c348c4f03ac025881d19920124025881d0c4e322a5dec03f002d2ec61db856717620db45dac46309f1189e40e80e3009601143138def1789189e40e804b008a189c5e247d3849e1f4a313c22904420864313497187e2178a3e9c0010af21bbc2ac8bbc8c4f012c40e815f195a055c60080051972333c555817f04f201bc07180a5008603643b7800d002a055431383b70ace164c5d8836b06da0fc42318489039633342f18c710426153c12781f90d3225c2313c48f0096057c6568aab155201b466585790dde2ed4530852f0946334c3138ccd0ada0fc422d836f0c7211c42d787d30999298653084f8976b12742318cd30c4e33342b683f106dd2986247853307de116c31c85af03ca20542ba875906de1fd423884cc903b001413c80eb01c601240228043103a37cc5308def1771298613c8df301c637bc5da8a6114be382e1d5837f06fa150c2a484a109362ec427c83e307a2328e006836a976314cc1f78456903b207400280eb00922ec46464c978ada0fec1b34c31875a365a5fdc56d07f60dba5d8c0e300920114021882d99122a6c5d88a9d075605fc06c876f06fe0df400685430942126c1b5836d0a1e13e240ec00501d601bc071804500da055c0af881d178e010c2cf8cbb180620b466b8be5875a0dfa3bac83d0ee920b61148cdb195e05fc2cf82190b4607942ba803f10592f4601f857507f608241b781af0a120c340ca482d8dde2ab4557804307061dbc24784a1094a126c66f84f90c4e33641fd836f08e211fc2668cdd0fee094c2aa86690d1a) (ReplayFast.packedGroup 6 0x14ec2d74ed38906363a763c05d06f93a8e02e89709d1719ac37986ce95270f340514a9195222a4c27c42a385e60a8a731c3d506a939562ab85aa9c73158c2e94e3187aa2fea6f0c70d0cd61c2a6dac56d06d530166d38c049763139c2444bab8b3e0e024b8c5910701210e02a8e54907716746f04835809238c2413c3971c7101ee024807a8fbf01543ef481f87263a8a407c0511d15201e3878970900b1c445d847fd88422eaa0bec16d02f905ee0b6817a82f305b40bc47fb8e1e36d238dc70f0e351c76387871c8fef0e7476347cd8de2398a3c3c7cd0f0d1f9640388048f7f201c3f2476d8f7e1db23f1c7fd0fed1f8641387e28ee7209c3b9474f90861d3a3dec8430fc11eee40f8834801320ec0044541901e150226dc7fb09b50b7e3de82de8e9f1eec16f40098e9e0022723c71f0ad6391a768c59706f539ce1ca8e729b771c4c6dd4e138ab6384a061c16f01851cbe388872e94c3148c53044a380c2128a08ac171022919de38986768bc71c542f1472d8e221cb2395c7110e551ca63888728830f05bc0c347318e221cc2344c59b0d1137ce0348df29b3f144c6cf4ecf87e60daa766c2290c653b2e23184a69bdf04d400b40fb81f637ba75cc39d1d710a363a5869d0e91085e252859b051a38b2109c21305ca085a717c3af06fd38a60288e511c5238ba75bc39d1d6d3b2602e837e9d8f00a475b4ec580ba3b0e2cb837e985f15ec6178e3a9d83175c30b4e7f8ada39fa3cdc7bf0f353afe1e684069d7b16543674ebb8bae153a75cc02917ca36e475b4c2f985e16b274ec6f51d393ade2ab8e3e9d6b008403c4eb38b3a0a2c7164eb197f213e4088846e9d5f00540964ead821e13e2711c4811c453aae10d81b29d5315fc7444ea781ca01da752c065052e380a731c56b1cc53a8e2aa86e91c4d3a8600e80789d3f018c1c14e9d8cd633c62b88cf09beb01a46fa4e7b8e3e185a70ace150ed938ae24f8e7a8d13019c25283808bcf179c344483d80a238aa40dc50f09111e4e41e881a80f709fc3c9807a9093005407047b990921ee416f4e9b8b8e153a736c5911cd93a6608484750052047274bc66b0d9d1f7e24987de9cb7175c323861a8fbf162c3ef827d1cb53a562c883b506fd20de35f88370f351236364829e8917122c26f848c9d0f01547434e9389ba129a748c6c909591f7e3ef83749d1f13bc27484a68ef720ec3bd4e8d806a04b2745c53b1d1309f40da4e7f807239fa743c5870fbe01ea3e7c7cf08ea20f43f984d09d0b124c1ba4e51821204ca3efce510fbd3a0e0bf8d649d031f3c41e876700f139fe1ff836a9cfb0ff41f584f89cdb159c7364e7b893213e273cc21901b539de01a80ba9ceb20f43e78e449ce7012c2c34e7185220a5417f4e6f8c8e39a241bc7bf106d203641e880d0a8133c624182670d65000e001813280fb012403dc58919e1000603d800100f939b61d685d29cd700841ab4e698bae18c2733c6470b1a18c2732c6471c19398e335871f0d5939860f882fe986730cc3e74e5f8042391272ec589050606d272dc58b0369396606d8e578312038272ac58b036a0dd413c848f0da9161e2c3849106e9394e01e8168903320643cd47db9bbe1f6a728c7fd0f31393e2ca8da51c9b15343174e4b8aa616b2724c54d0c6d391e30c854d0d5939162ae847306ad12be12586b2895b12b427384ae9c0b01a47024e4388c612aa720c66b0ae2153a71fc47506ad38f601a8dcc9c770a0c71748198f7e20642d444978b0e125c1ba4e399c4e012c40b8e3780f21dae3fe876a9c6b166c150c05d07010a7e14f82eb054138ce35682410c4138c60d98c4100f138be2bf8051036938b633586f50da938ae084827d036a04cc714c7970efb207c3be497380c60dfa13bc1a7025609d613b82e304e925be09f852709551ade1db85670ba51ac635889b5061625ba358c30506020c0c4b946218d6e151c358461d8c42151430e47a1904e1e824f5c6810d0a27aa3d1c7cd0f45389e2be85ac9c4b15d40d74e2388fa13e2710c0970171387e33586ae9c3b19ac2b886ae9c3718dc32f4e19865a0a62683ce111c32341a70bc4311c2d341e7088d069c331bb46b14e17819618945f54e158f7e20625cec6ef0dda2e72709c02303f20672708c6ef0dd23422707c66b1b49382e04b80d69c131c443a346d78cd61aca369c6d30a961b5a703ccd919b618ec66b4e038b3a07126fec32b1bf920e6284850b06dd1ebe41c87ae9bf3084410b81eb0175378636886cf052e12a26e6c0970175370e0b980ba9b77119433b4829907a20a26b2c09701b1345e0f5801699e309fc0da4ce78dd21bbc68b4cb580aa0dd2649c78d1057207c4154c8f847a0bfa643c5990a9d310631a8764987f0b9c27c487b80ae2f4243bcc3f10f619fc43b4c3f8d021a1444b4c3b80ee1e2e3c58c33907a1d9a617c6351021302e03b87d98fb220ec3b24bb780262eda566c1e9045929d6566824f14e9190e38786429813153c389867109f11c662808718980f20ec3ec440389ca13dc2014c058b1a174a5fcc71317f12fee2ab839b06a92fe633684f897eb093c2ac8027033d2f962ab839d0b591e4e157879310761ec25e8c1e9013a035a5d8c6ab0e592eae1e484ff07b5030e09f8527030d02fe05f800d018529860b68327019a05f24e7c5cb088e199240ec31f1039))) (q (q (ReplayFast.packedGroup 6 0xbe41778a6b008200143b38ddf1c7e3bc429d83d30396068c54d822f0c3620d47ad854904362aa47928a6281fb396c55284e509e600bc535848708ea21d40e88ab905f20bbc54d822f01fa298c10d88d490eb396c552802f0062294c556840307aa21d27adc05502e605bc1c68f271fe921d65458a6b05f20b9c17782f502e605bc04281d103b208bc550826f01ae093c53180e710e9396e27b8a5305f20b9c01f820f006628d400c8e5b1eb6164c2c8858f15362aa456084910fb1396e2b1835d076e0eb45568aa9081e396c55c4f5b806628d401e803f151613942798f5b0caa0fc435b847f0c3a1a742444f5b8032158c55680eb074a00043b38bb3158a194c2e98f3b0e062af47998aa089ef3fc455a8a5309ee2a940198a351eb60e141ca83a91ff53d6e0198a35007e2a2c00c8f5b1c2513de5298ab51fe213dc27284f3069a0f642048ffd03f22a2c01d8a6b090e11d44894ffb9ff62ac27fec4e509ee0d342048a53156a0f6417382f9042a230a7fdcd9715513fe61c280009ca3011c72840fd82e605bc07e4ff782e605bc0704ff581c2298a7f9c32106753fc60b88fef82e6005a7f6c3af075a077a07ec0fd01ad3fae0de81e2900b144418a88049fd306e40dd83829fcf06dc7f2c2c103c53f8e09482cb02d13f862fc86050a9d1f1629386c902a212aa142c31d050a0cec3d7c7af0f893f7e38a85dd09f1053e223835d078d05260a4814f002d3f7623184869fb709b47e34fd983de08ca7ebc6030bee153a354c6970d52153a7eac54b0a861aca7e9c3c7078216441c14fd18b6a3f3e1bb83be840313bc27484aa83fb080416d81fc9f9b349c5a4838d1a853f2e2ec83d09f6f022c7db4fc985ae3f127cbc2e505c206e47cb4fc78ae606ba7e2c1b903b508d616081bd03b508c611a82ed04613f0e0db829e8f4b1e9410e4fc18a021fea7dfc46b02293ef61888de28f53137c255421f843e1ea420c446f8a0e1c72087c10f0ce211ba7ddc21f0f0a1e9a7dcc7a5043d201e28388069f6f0b5c2e681e49f6b0f241ef4fb38e6a3ec634f872c8383070470c4faf8c0e17ec2a74fad86121a1c38d4f87862e3e1a7d3c0b11f4d3eae0d0826e9f53164c2e94fa78156005a7d2c0d102a93e8e27484069f4315b41b64d919b221c727cfc4ef080d3e7609484889f0f14347c34f9b8ae20daa7ccc46702293e5e068822c9f0f1ce47c34f959bb21c627c9c71f04213e460d082709f1f118c2544f8d8ff6237a7c5c3c908313e2603080169f0f182c6f14f858c1a3e0e05a82149ddb16547764f818b360dea7bfc2f304213df623184849ef70bb41084f798a0a19fc38d4f778be224d27bac32b04651ea63d487ee9ee7166c76447bf8f7e21127b8c3d109f13dbe10781ed0c2d3db624484851ed700f46da4f698ad61abc2a686169ecf06dc1164f6580ce0df27b1c7730f051f6602483950b1601e43ec83749d470ed475147639e6609443b14f6180563ccc6e48e449ebf0b5c2e9410b80be042a7aec10d04913c360308f0c909305fc02f884902a93d6e3c7876b000b001403c4f59812e03dc06d4edf80c63b0a75bc0211d023912619c01d1d4230cc75b447988f23b7a7abc57f0dde2f92726c54b1c993d5601c83fd06d538fe00e839f1c7d3d4e3e0833c9e8b15d47a24f518c9e1ada7a7c78b033d3d3601c83689e9712841c14f498aea00fc1b74f478a9a15143594ea7803601147534005800a00027a2c03f06d93d0e3b28c071d091eb63d6819e9d0703dc7414f4184360a22769c3ab09b511862ab84609d9f159c1db84da8a0700f476944db80723b3a230c35706aa140c23083df0fc2136a791c5671e453cfe07b8e209e7b123c1c14c3180d230c2799c2511e653cee2b286fd0ba53ce60338d969e6f15841aa4f358b223c92793c585003603947934f338abe067a731c5611cc53cc609482729e5f0f2c2f14f2d847a0a723b1c763055d1eb63d6811c9e57018c6cb4f298b0a01240748f27843601dc62081b29e4b0ec44b94f23875a0daa014c029049e067a744c0511d112eee015838b033e2eec7134f21847a0cb414e4f1f89ba12aa78ec54306fd3c6e1898da29e3304a46c64f17827204526e5c02b0ac238fc1278dca9e2b124c1c783749dab163476a4f1385da085274ac05d1d2913367428493099a1f72788c05d1b2d37b65d9819e8f5b37b43c643238a6e1172144c57f036509363b38765176618d40cf819d036606d4183824d03ce0c8c3a787ad0511102e0248ea0880b1014270840a9de300a47784e798b16015431a8e7903653c3e306865e9e1b08a42cc81c4985b124c6164f0b865e0a72784c6d908da19cc08a4f079026377c2128bfa9d0b014c7424f058d1e153a781c4931e0305746144eff8c7e31e277ec23d04dd3bee1228dba83e307c42a74ef9892a1afa77bc48306dd3bd62a48616990702640fa4c2b990630aa2d3cdb90b4d3bce37b8c7e9de311d41a94eef8fa21f72774c58709223ba2776cda90db13bae28687289dd31f743e884ce9d53014475447cf8f9e1fda2d8c0910b613b9e28484869dcb19ac3788ebc9dc7048c08a4ee18aaa1bac2d64e31804a38c276fc55d06ad3b7624a8c7c9db700cc76cc56706d530b62488c2c9daf026c05d4ed58c9a174a745c58f1d15320e2498495190516c65d78ec718e6104463845af8b62) (ReplayFast.packedGroup 6 0x2c01c8035154a29ac07c8a63008a30ca07cc0f702de3592037c16b0c622ad4037846108f203e403b447982e205cc021801688c32ad40b980e3017211846e4851e81f31d9c6ef851e80df03e452c816b0c6205cc0608dc303ee038c23c806f0f1e1dac03b8049008a03dc52f4479956a05cc060820b151505ae3188355156903e63188ab501f2175c55a81731552012c2be816b06aa01dc3b3876b1bbe2ecc40b84610a3e030401c80351cc62a9453585ab1c4e0d5c23c86390db611c455e8e47200d147e1e983f907fe2ab45fd8aa488c32ad40fb820b00de2a2a1aac173133d05ae0258ab502e6038c0b58019004202ec1ff8aa482d7038c55a817302d602ec80480b907a60ffc55681f704162a945fd8a8b0fae1d74037416b81c615f451680a502d600e401b8e63154a2a2c52880bf03ee01bc3c4878f180e1f541ba83550792147c212846094a300e4552857d156a0fe45568f0708623952527c1f7018103e65278631157203e471d499f8032294207cc061133e03e46db4a4f8c620be4177822f15522ae420a8a4f14c52946010801f154a2a2c1ff820b0181293e0b7899f01f20372318c0fd0c62018454d863114a2403c07e805f15523fdc53d463194a22aa407e804300b22ac41cb900500ca293c00d80770eca301c53180fd00ca2ad420884151e862a1454385d70b32192c0dc86309e8715f47424a4f8afa0e5c5278f4300014016802900f8036294a802ca63072e016417782f9045a2ad420a841115722ab42eb864b200a302c5604ea78bae19243174e3b9552298c20a8ab894a338ec07e8069201e0bbc03182f9045a002c55a8ea7202a294454d501587563fea528cab914a203f4021805920221e643b5807720272ac41d08aa4a02316140d9821b14c5403e17780fd00c60be4034822d00862ad471d8ea7201a2ae45528a9b14c62ac452983a11e4d40361d5900a9d4f175c2cb864b0c6138ee17780fd00c60be4034822d00ce2ad454d8a631562294c53d8aad0afe006c1d38f291d4e2ae43b387650ed6175c2cb8ddf0c6a205c7188e3b154a2b047208abd0aaa16ac31c862e9bef37dc38e500b87e22e92804c3f91b85401e17384e50c3a186c2b5872ca00b16543185003898222ca800c37107851d5e24187568f5b157c12a87ac9fff1f2c0ce4c3b85f20b9c0b980bb017e00dc1084a5982e205cc0348016949b0eb476a4a318ac200ac61d819c80eb0e1403a4a2f83f22a2a070c06101c1267e556840f15511e863d087c692ab25544cf80e501ce29024cfca2f01d229624aaca31149a03ac53343399b0e0ce23efc3950fbd016607e82f909da0bbc2798a531ffe298c0728a3500b2016c02e8a7b045a2aa4254849302ce2a6c53d82ef05ea05bc550829904fa2554063899e9fff015c031806100be28d45548a9b14f6006c7fbc4930fb13fd62558ec69c7f15b401983b91c7d3f6e16281451eb71b2414e4e678bae399a778c17102e600cc00b4e1585f20bbc70a4ebb8596076a72dc68f0ced39160a281689c2b08bc7fb4a51803e006c528403b80763f6a605c04b181639ca617c76700e52f962a6861e8daf19242ca8e0c800b006c00244f780960dd20b0c5d7190d03f627b8a5301fa2ac40b08aa10dae28d400d83a9000a1d9c3b58ddf1766205c3778c2f154a155c7228be51e4a2af42bb8579158215ac3358ebb157130be0b881731cb6005a36bc0fd1562058455084f70dae3fc40198031005e2a945458dcb14d51b5e1ce8ff51ffd05860b08ff0849b059c0ef416181fa2ac452984f709da13cc00c8e63049a2a6c36b8ac102c212ac617838507262eac5544c2f9cc63bc479241619582058451a83a9000a385479246d79cc600640e6859d146a0ea436b8aa51eb6057c53d424d9cc600641528a2d14a605ac2bf8c2f14f605840ad8a3514d60ea4024800518661dac5528817007e3c941268a8a9fff0e141ce83a31ffb2a945568ffb8ada38fa617cc2f07520e7451a8ff580662a92617c57f1cc6294c17c82e709ca13cc6178ac11de216ac2d686390db61ba455e8ac50ad619ac38f87cd0d5e04ac1328487041e0d9430e4ef18032204c40b8ddf0ed63bc40028a34985f1b8c61746d7838e001454587671bbe2ecc7228357033e2af4238824b0ad61bd436b4f5b808e0ea47318019007e00f45458a6b1d421d9c3b58bb3102e067c12a8abd1e4a2b0437a866b05170a2c3684f258af61b8c2d64ef1806600bc55287f714d5398e2ab8559154a00fc5454e5b807e00f45458bf514d538fe1f8836a81fb05c40b980fd002d21d60258078906b0e7c3b387651bbe301c72f8e73157a1bcc56044038a92187a07ece5b154a006427b856305f20b9c07e86470bae100c51a8031005e083c5458a6b0c36158423a83d306b21f5c3ae81d900522a82201c0fd0b1a13dc2b185d70a9e191c72d8aa50032294c1cf84031baa2aa4002853b80960e7c3b387651bbe301c72f8587157a19ac560440380da2a945298aad080621d430d81a3008103f672d8aa50032294c07e8a35073e14ec55683d510ea29ac41a8ef090eb0e7c00c803b1516398c41ac7d70eda001229dce5b154a03f451a839f003213dc52982f905ce195429d803b041e2a2c2b080050ece377c72f8355157a0f4c30e871f158914ee27b86551cb62a9407e8a35073e2ae400c856314a6)) (q (ReplayFast.packedGroup 6 0x5a865c3252029408e3899022a12f00d401b8274976b143c5da4b63a12e2d8c07280e916f543263358dab0d59431e23584f8a18b0c0c19e50c384de15cc13950c183023ac27fdc23d1ff53eee0f38fba80b707740f2805b038942fe5e581f9175d03c603680f0a17b144c3048730a0ef049483b50bb8b26071285cc5cb0e1942de2e6870ca16b143c20050b38a4e05440c350b18b361b427ddc6251f7542be2e68664a15b369425650ab89ba121a854c4f109c6121a57ac0eb15e9429e02b805b045905060a081c09ef73dec1a550a586de3d2401c820ea14711a436086932069428637e8742a13f0574622509d82ba12b284dc38b1681426611e8298a10f421c5954b6395e62d8c0758bc6a12f2bcc57580e7163d42562db854e97a32f447058214a127062c06e50918b1e1b4212ec25d05fd423e08b8168a11b07940ee805b1c053c9e3038f269927324c346508b860a1c6a844c60b0e662af2843cb8101ca2f3a842c6a5210704a413a50818b960f1283fc6a3035209d283ec60d04251e0e2188782a0f7017c02b81688f0740540648782a0f313bc2545077834e09d283ac6ab1e8541ce0488456a0e30494137506f8c121cba836c321202941ae0a18379095941a626f84ef0811419e19880c2a0cb173432e5059825208fc82c506389ba3e8a830c60d1b99417e38a81ed05fd06b618981ad0d4609c282ec305208d416e2e587089bdf04ec6f74d9d8bda079c0fd47839b3a1e0a82cc1351f31415e19b90559b1205ea829c1a103b94146193817ca09f05c411f8d92a077035481d4fb5994a318413e8d0c8f7f201c3df8fb4a00b031c1939004a09b018406d504b835637323d2c31f103a079c3d287c0a0931ab413950178a1e405a808c5cf2021411e6c38f52958308f40db8ac0a08b0d6c20250439b1205f27dac5070be23ed2820cf4903c940fe0978168a07b0c4c179825d041d40ee0698016a07306a404881e4a06f17443865035848219da819c5d10e1140c638e88479ffa211a817c1a104e92ac61898ab0a05b08fc00b502b9b2609042a750298a1e0d6c7c484849f7729841938fbaa04f0e0c1e241f587960f340fa502583e20bfa710c0371c41408e12082fea04306b4109501f83d6036a80ec03906dd406e338854ea0330f1c1df805d0705405e1ad8400a02b0324291817ca02706ac1095011836e403e04881e29f6b029c2128fb4a01311942424f418be23d02803c1ed1e5d4016290817c9ffb1d8419e4ffb865e0bfa7d6c1a1157209ba7cec1ed0bc53cde2e78f369f2304c4290817a9f1313bc200446f8bd611ba7bfc12909153de6788865c9ecf08f409e829c9e870d6c24546c78d861b1c2a74f41814e07fa785c23d1e153cde0488f2983420792793c313035a3c560f482109e2318a4315854e987f144c61f44b7871612da43ac39510e9302e1ca8c0a977715845dd47cf873a1f3a421c555108520d62af8834949b159c5264235810208d2783c3131f21102e1d4840a9def014c78a4edb80923d0255ec31515793a9e0158f369cdf165475345058a0a3eb272fc39f1cbd39962cb8f4a892f014c24b4ce78dc6339a53dc56f14f502a613080a894bf15c452f4e6387763b6a5d5c0691755389601f8e24987f1c441f883e3187e378a72ac4ff086e14b271ecba51cfe083a71dc31502521aac1394e37836e386270ac50b089614e2706c6a5091138266e4854f0e2609046c94dc9837618ac6d94c33865a3d9a5fdc4dd09ce2b8e3528f9c958304f41978298957b1a7c3954ab985e60b8c558c1a104212aa61178233012e3e2254dc31315352a8618982cd03422a6e7bf8f90950f0c147bc4a8585da0b84306821485bf1854397427b9c122b8a10ec31d03ce0cdc16f827b043929ee01b820b035d29ae1f483fb09f1209e2b58160896f00842ab857d00f2209c3b387651bbe301c1ab84b709ed298e07b8e3c851301241444a5f807a3bda528c3bb1e2128c6015856106ad11860b8817308c128b62eb899f8b2e18b2421c57b0dba16b241ac255033d1f5e005837e8c630d6c1e3453b8dd216b21aac69d0e5903e61f88616805300a451a808101f23fc20b5c15d095503e6005802d01f901be0158561033900a60148aad156a03e4554806f081e18c455c4029956a00a407c8aa906aa012c037817308f22a940b580211552012c27684f301fa016403b8c0b0eca20d429d8ac10c6a301c2c78843153606f403284a90da911e61db8ffa86ab0e141c683911ff903e60148ab501f20e941cf8aad202a2a9207cc0f900c6298c177802914b20be41168a9b009201bc2c88ab506aa294c793847886ab03e4177802914b20be4031822d153601240378591156a0d5403c87650c6a404423cce6f157103e67f88029801603f401c8aa5073e002c07e803514d600dc5458039154a01bc01481cf1b962a82014c0291552002c07e801900de01b455a847915362ab43eb8ab91e5203e453147d78b223992014c00b01fa00d45358037151600e45528019156a01bc02580291542073c3188ab91c2a10545314029805238dc3c7475d81ee3592318c6470b1a383228fc617016e1862014c561005111e62c8800b01fa00dc2b186550762174c16b81da80df2ad4318806f070a39fc809406f80de2ac2230c037002d05ae1fc90090182038c0fb820b14622a2a037c63100de) (ReplayFast.packedGroup 6 0x2e0437b921b192a48640eb86f71de6008c63f4ef3a4321bdc3798cb71de633d436d876304fa427a779c1d71de5486690e86f72431487637b8b2aa43707445959219872a335290bd217072a0e946a6521796a60e3c5a34e899d1235341cc8d24984f093c1288c26a41f483c66a5215873e3492909d213167e0e645a95213874a0e7c698521187120e5459f520f8712331a744c371071e3a22906ca5119a9482e6c6837a996f1bec37b8cb6996b162c65a4e899a620e246a6468d99fa34fc6408c53193a09f412882ae8a7f1a3429f8e88a413160c405520798e63424902c255181d480e02e8dd4a403327c1c48c9ca3ff2c6c1c48b1ca3fb13bc2708484a3f7137424251f98a4a3e3a8fbc509090a27fe2738538886727fc4458433111d27fe21f843913fd47d62878484910f10f42218886a3e731cc6b682511a193dee1878f7aa3e332141c48c80a3df14246c651ed85aa1cfc85c4f31847a0adc7984d91860a17b46c890c4a3d71cdc7de51e98d3e47028f3c60923bd4796188873b20dd455639b9154a3c7131442b51e18b220dea8efc73321f14436180910ca3bb0b5c81b5075825241d2808c2c1202112de02584b690eb007c43a5161862e4582878c2c121e1383e3788e0ea0ef0b2c83b4835804e20d2896c247225939960338e648f4f0be401485e505ce085210ec7a7043937de2808df6a3b724548ecc4b3122544960b89124a3af09c48eac50304dd474e185871aa3a3051474851cf8b361b62842c2cf21094736008800b0181400e80188ac9e2f047c78b51cb8ae20dba828c0c720a10e060338380a393004400580b8a30f461c29651c78b3e153a80ec3ff203947160f985e2a38713bc2708488a3830c5439851bf85d60b84138504b862608448258214a37b2e942455097a12e37328ddc501121d46e66f981e2a36f10e421f89069dc7119c771518f8482463a7fdc16f1ff546d630590dc93c713fc27e89e2a3673d142024f1788d63c5a8d8c8c1098a23228d7c907098a24628d6c8d3098a23628d5c145213146a65d283670f2215c413a51a7a316197a8d2c5b70389468e2b2856904e146862b3836ca33f3624862519d860623228cdc329065637ca8ccc4ff09fa244a511cd9911e9286651184bb09822862511ca23096628828cbc3150d521cc28cac51308012f962a38be4a327180c304836e93e314746e981788083069c02049dd93ba13144f840b38166005a771c23f1dc53c5e11f8f168807150c20151918a0213fc48d518f8d3236ea8c6c50109fa248a8c5c56d06cd40762b6901ca3130c0c18288caa30f1dfc0bd5185814e22aa821c3212085460e0bf8168a30315c4356517f847e047c08a517d827e12a28bdc05f00c242624adc50109fe256a4f3c50109fe279a8bcd02d05fd414e1659052a2ef152c2a186ac908f0c14423908a9d77068475d51758a3a0c848b9c52d0efe05f219cc33902f9283628084ff09fa2832824c2730cd6430c82451718026002c09650e18d22438287cc51121f128761828d8a938315cc35749bb937628744e049bb8d0226ea251c4a31ce145be2b781aea2db01940e2516b9c4a06bc2b78400a0ff0b3483f5169805a37328b3c00d001603628b2c0150026035a80dd01b09f1458e12482fea2c3184434d872aa257077489581daa2bf0b2c0d3808703b545763398248a1e304dc878515b8d4a3cc28acc1670e153abe7578e76a2af149c72149bb8cfe26ea512c329144945561888354a2a7086c64a47af84861eba8a8c3010679453e182871ca29b11a427c514b96420e4c58e51498d821b147d751478b3630228a2c54b1c911ebe1618e3684b31e043d5825885bf0c5c16f428784760c7486c87af050d44ce0d19132a2870c5c17f5141834a084a89fc1a503b942562e19094a27b0b5c2e681e2a277027c1e851399c3a122250ec685143944de33786aea26b15ac2045133816e083a898c67508d60922897c1b7065a36ca896c46d0ced0a1611d8284a25702442e94285854e0a12894c2490ce61c22893c2d70e154496389824705fd448e00a800f0175448609e851302de149c2318e430d9a13e41e589bca23f173c32e511d8d3a367a12bc23b054e095a88dc1a3010e079288cc1a50d69445e364870aa22b18cc6794a25857e0d2a1aac51106a926ae51289aaa227068c05b8212a2231cfc782510f805a02ea317c5430c5d4436156833aa21718243945109812205a2883ca6b09091a0e2898682a1db077487681e2a20b1a7438351038cd61b42880c32b05a20d2a87fc32b1e0b0b4c1a546838c1e1a6c394467d8a261cbc39685fd0c1e3c1215dc32905760d2a2a0c67d0d06150287ec5910a9d28963128a248c63173c31850fb8d3a1c3287cc69d0e5142ce19790b2a1ef19ac7ea86d0a1eb17440f150f398660bcc71b50f1848638da877c0c5186543b60188fc6a1d71a446dd50e98ad2084a822c4472089439e01881689f231a843864d99864a3e4219bc5430d5d095e19b8d9904ad43962b286aea1c70cac1a550e18d42153a5c1cb83165e03945e941fb860607ea560c2cb1581437e01781daa0e3069c83850dd862a1aac2888730a1b70ddc1e250d9863a0cda86bc5690aca09d286ac46321a70d6c6fd50d1846608bc0308d64a19f015c6b250cd837608c2730c7151cc10536231850f06b612120a3c14d028e)))) (q (q (q (ReplayFast.packedGroup 6 0x140e381cb0b3e098c2b7857315660bf414d8ab685fb00845518abf0dd616bc73a881285371c5431c863b0c5a2aea13ecaa701f209f4002428981f22aaa13ec5751556098e38a8713238d03e613e8a37000a072c55980050e2a1c4c2be839704c615d4643828905361bbc72585af0c720bf438a8711156e03e455742fd8c7e2aea14dc00504c647c42ce81bf03761c543898575190e0e5c2be8811180e13dc2478ac31576125c20a8a7d10922992144c005038e2a8a132c7130b3a0a5c36c4263896e2a9a10cc7130b3a1b3a002ca9d04fa001451b40778e2642c2002ca0b000a18d44088263053601dc1cb8aa70432099203bca0b04c6001431a88110f321dac14d807704cb207c55f4263800a18d440887990ed61e546ef8a0b0afe0a6c131826500ee47c417e828884c7098c132c265154e397c55f42658e261c4413285730d6a270423886ff15ae155c1d08e6a84c710741d3807704c50e9e03b857f08160e9c1d58aaa881740348058ad9070a14ea1d3c57505f60ba427184f11e8a136c244821513c10bf62aa8abe85132abc1d392010b55001650583a90009098e2a9855515ce2b7c8068ad88433008410c40058536282c002857f00922a9c010855704322afc4ea853a8433155c389871104ca15cc35a89c108e21b6c1ab8db918890016505829b03aa1c5427a871305fa13ac27187110aea001410c91471586210c55f826513821bfc5634219800a47c414482190afe01240da87130e222aac40f8abf04ca270403b86f50d7a168203bc5750e261c4413286b50906102c5364005a3e2204460380051576165c2ca8aab1ce62b0a002c28904323b6c5328005155e18fc1314005902e1dac408857f009201dc07185f5000a29522facc070aea3b4c04b8aab1d0a39e402f8a7c80ef01dc00d801d14aa29b41f98a6284c7205c3b588130f2615d4024857f0e2a13d417e84eb09c6098c71281f7196a01dc00d801d14aa29b453d8ab70aa6175420785f5101a2aac1e9914714be2b0c3348abe996b038c0758a55012e103c5558ae980c6036a131c2631d4229b235ec57f0e261c443b2876b180e205c65a86330c7216bc2d586db0d7a155457482651381282e14d81d5156527861318e248b5b0b2c712429b84fa078c7408aa305e20bdc2d685bb0b6e163c2de829b1d0e0ba41788ee10696282c4e882ab13c13b863888eb58e86064c3a24e878ad22b6c1ca8aaa9d0309f451b4adb8e2a1c4c87e4a9f9d0239aa3abc03f0ead2a0e2c881e293ab205c3b589d480f71b9c03d49d587423ad22d4c5530c7616a22d6c569158909f62d683851d0e09f47b98393155509f60ae8e870b5a074c0e481d71fea13ac27884b1213e0bdc1788299070a3b841c98f4515962a7c5418adb1eae09f424a883d13aa29cc24187089feb05742d6838509d613c47fa4f578dc61bbc5674ee187260e745684e8783ae2aca2d6c1d7156616b40e981c9153a18d45518ea902ba29f22d6c1d30392075c4088ab3153a2a8c2d68ac30afe3b8455f87151eae1bbc55385af1c96390455b85951c7e2aec31f8aae8b5b15fc37285af0b5a392c2ab8ab7154e47c471f8aaf1d0e480631f8aab0b2e2aea8f8c7150e2615d42a7509f8afa15fc54f4fbb9e8a11147a44fb38f9601ba751c01107a13a26229844b017e19445c04ca98ae247ba635c73f0592438a62dc4370bd637da622c57f0b592c2e3798e1e960b110c06387b295c31134306866095330c8428e882e949703347dd480f861617b46fb47b38a3a14048b947b1819210bc8ba468d862a14347d9402385564362001ccb70df61bcc37b86db070a173401180030d1a1ec40eb81d1194a32746548c6b0aba11cc900802b1e663a8c3c6878f091e1f443ea84cb06b214ac1e9810308bd1ec637b80230f62484490a8b468f631bdc1c280230d1a331c1cf8e05162d1a3637b8023198e1bdc01183850d1a1a24907468d8dee0e7c3d8868d03ae2caa3d8c6db0dee1bcc65b80230df6000c1c4839f1ab635b49018b608d1b1b6c37b8cb700460e24239868d23e2316c128853e8d1b1b6c37b8cb708e60e7c34682510a7e3112346c6f7070a163c7648b1080070e1420e92131d12075c0e88ea30d12123c3d983991a7e32043468c530f6209f4028877b00061d8a3d9c3991939008e37b80230f66203c1c78a4b242e074464f4a4b94a20e946188b16901f32940e88c31242d1ece0118385196e171c37d86f30dee1ecc90b803303ae0db440791f31ada11c436d853f02ba3182407c0230dee1ecc90b838f24191ece01186f30dee482c3d9880f15c22a641d281d71495203e37b86f30046427c90587b3070a1a245858cb70b8e163c36d8b05074a31cc7a28ba508e214fc129880f18412c1684f8a510dee1bcc011920b0f660e143448b0b196e171c2c786db16223d145d284710a7e094c582880f86f61b0424f92190a9d14fe13e82af0f6214fc31a880ea41735b41d28a5116c11ece65b86f700460e143448b0b04fa171c36d82510abe482c1b68471055e14fe3d987b1105218d429f4b0b98c20e945288b0aa4370bd41778298a4330f2c711520b80321d8a84fc5c70b1e2b12011c5c70b1e008c562c7130e2a153a011c6f7158a0e14011909f00460e142c787d6a13f3bcc2e386f30b1e0db41b583ef07c6388c9054ef3893e3e02011cecf0dee) (ReplayFast.packedGroup 6 0x7a407b8ab093ab2abc4ea826194ca2cd207bc0f70ac6058c79440f7865629e42f280291b2609840f4830d204600d48278aa9069619242eb902b190e16542c68abf01ee373430a8709151d29e60c982f7061a0014138871106560d2c53c874321421a8c00287150e2607740dd854e94f30cac186834b0e7e29e253ed03b046529e618682f7000a09bc138824d0e261c4409486ad234640e253bc00505f6402c1078649155129ce008800b017529c67438ba52109070611e81c094df08f415b827294db0c8482390508fc313fc19085f114790f6e1e484250ee61f846ee80ed07b6105c036834d200129a66c48a60949315946f54a478efe0d0251fc51d20a128f6182903088c307a41168da308c2083a51ccd8714c128ce00f80491ffe06d2503c20504120bfa502c58f0ce6153a085c097006a042a501c6ab1b1926e62ff854e936f16546f185d70f69209e41385d70d2a187a2fac5d70b2e153a00dc045003617d24d7c5cb0e0920ee17b871105d2001413786b49027149476546f98cd61bc436a4559807240741b784f78ae21cc227ac5d901360f4225bc37f0a920f4217ecdd500163c8a145c05d1c5d09f601a8f3e84cb00cc1b4424d84fa381414586f904fa26bc12680050e2a13d438984eb09c613c441d82fd152215f413284b70ab216742a78e410aa229a47138811180e3a1427b8a7902b228ca2acc4f109ea001427584e3152209942538a06896f09f417e84f109ea001427584e31522099412689af10760a2c37c85a305d20bdc25b86b9094e280c4db91d50e1112de13e82fd000a093414586f90e2a0ba417b8a970b3a390413889b884cb0014247849109262a5c1328a7885fb093414586f9000a0ba417b82fd0a0609bc4dc824d04fa1be4389871505160bf42b8854f0a0613c4275859d094e12dc2ac8491140d1566565824f14e512de53b8ace85fb09344d7855904fa20ec37c82fd14fa29a42be8e271022205c603876b1d0a12dc0ab8a7e896f094443a8a8902b2291a17ec00505ee0ba412682710df226e2145c6f904fa26bc1268ac715662a342ac883b05162b24568857d1c4e204c40888171766301c3b58bf51d0a21d45388a8102b228f2145c83b05fa2b2c2be8559096e389c75c8a39102229bc0ac8c07051520ee38984eb09e21b6c41d8f5685fb1bbc7b08a6d05fa12dc55542fd8ab21c4c275871109e228fc5238bbb1c4e092c4098ddf17660bf4753806f08e21ad4310856b0de229142538a490be212445024a6d9b96058c5364a8d800a2a32559ce0504f91be64d7827d07261be2551c761054e436203bc4eb09e201da13ec9af0b46093400281dc80ef01dc13e4a9d8e26138c38884f10d5e18842b88486952b1bc43108e1d090d29f656c8251159526be55989af14fa1c4c38a8ee894fb1c44563824d14fa170c75a4a8f83261d0a53ec0050e2a1c4c2a7859303b526be559824d158e001438982e905e21c4417b815d02c609bc0e88299153a26bc5348a758dfa43924d7c4f109d612ac00282f705d209bc55182f105ee0a6453e8ac3050212544d74a69800a29d45478a9504a629a253aca7504a209545374ee98b763a6a53bc005152e093c53b4a9d8dee471a126c24d2415098e02583951dd109369018ac7049a2a749068263241e2b0c1d48f251022301c73986f99c0a2aaa131c6f904c5093600281b10499483e0028559151948360b38a36a417480c55946ff8dfe1aba901cac70e061c44905920281f303e44d0520b8e2a1c4c84a520386921d12900c58f0d9d47c608080bea38f1c4c84851ab8a861b3a1a0c42f0681461e221882e9be3085410880971be145f617982e504dd02ce05680b288c315bc0b040fd88c203f2790c2b71e413c1e197813d056e3cb23a6c5110e99169e3648f068aaf155c2d35153979e454c67950fd865636ca84dc451213542c639b8abca1570d240f2509f8e7e172c385509b8b96198a806c1f919b1402e17d900a9a3714ac22b438b967e0e2c5a34d1986424312370cd191a3635ec3708d129a371b743758d1a9a3334646bf86e51af10e2e1c58b56a01700141084fb1862a3ec27fac00505f60ba4108446f860a11ba783c2c31f85221e2808f06886710cc21b88869eff0e5c59b4f678fc2200a783c30515313b8618f833c9db710842964ed3865e3d9a743c6a51efd1cae18b860b0e553a06288873b0c163ef273cc60b1e2939d639d880485670c341594e6b8d3e0c541394e318a22121a6dccab91e0d0ace11e82b304e532d62e5866498d70b348174c45887214b2582c0cd17e12b9e35a870c95bf14942544ad7999a31c40fc8b78959b040c22e4abf86562b3255dcccb073a32e255bc50d1057149429c468b803e3ccc2af82510f1a20ac3454aaf872a0ea41cf8d1e94cb0e241c98b3894c70e745a14a558a3a0c948c34a0b8f963cca504c2790da127861d0909a93ab0e641c48b4090930adc8d54843864e2c1240fc30d18d51e66293917c8b4f38c41cd85a68d7b175c2ed82328c5f150c2a4861a8beb0394039455588c642ac7c7453b8d563cc224bc30b0bda140438e440b8de215ac38f8e1e874f121c7cd848886af175c317861685fb00ac1ab429b8b363902145ce8514fd0a261bb84a684fb12a436942638e26167414540f98c4a2822002c00501f20e14702828881f303e4555827d1d02)) (q (ReplayFast.packedGroup 6 0x283e50784c114293c860a28f209f8b0b2c0d080811f891e8e0a187a29f27182c6d14f6787a215342a486d095c707a4107494d88c6143c57147e78d0e19fc4a647a38272005a395c063002d19868be8f9304e917a6788866089b31ccc305872b22c21a3c8d143dd9ece0f721efcd9f1baa15cc0f4816f066237746e4866f1e2207f679f854e833317a40cc81fc85bb0c0c6ca41ff8606110c27f80a70bde0b7472a84d907be1f9c3b087a303fd0b76181880110121e7c3b081ff83fe0b7486241ff814e17bc0ff524389fe24524dcc61113712a8e4048301154549062ce86d8a23306e4040913c9baf0b5c2e6870b1bae1c346f091192119311651f8d870ffe147427f8c44a47f29cc6b2517b86ca122a80fd17b203d438e16a873f21c51dfe1a0877f219548f6280852d1bb2201a523ca47147d3c6e0d081e10dfa09d26e9c51d1ba628fa4ecc73d215d1c4e38989d89e33079c78c4a7d866205bc306831303d23c9c78d90231fea02dc788904f14f93d8e7b180eca0330efc2cd9018a08b1834822421f8c4a087a906c5cd02ed190e185864298b70c2462d515ba41a1c6a4e7c60d139d2a3e2918a8e9baf17348ad870a951f18940668a611bae2a3a164c501247903de16480f697eb3c44119480f885a203a3d9c327085a03343d9433b8f8220fc19d86ed17e948f64038dd91db5482e33c920aa4770c848cf8a609e0b1cdc78242c7858e438a91cc81f032948de16380f6a46b06847db4e5b8ae20d9a2e0c5c10cc909161228e5aa467428c55e869f059e3f5c3628706a4631c1430185f7245f1b14360854e828f07bc0a3522d88d240d2915c5d91bc548a630887308293149c0a481869ee307b40f58f7094370d6c50d51078e22118c34e91070fa538a61418e28a44f0f2c2a75225a3920df2911c5251c8548866ff801706ca121a90fc6610d1e3c4290ec37b06fa150c005836aa4330dac58551f78a121ce429c84e70d3a477c8fb8f6b091148562cd8972a4270da41b3800b1e3948462a283d0a41f0d847ee520d8cf21c74905c5e52051480e1828ff29593142c56451d5811a05a28dfc5271f1d323e1868c8e9287032c06489429f73166c14542db834a170c0f2421f81960c7c217851b043e20bc1a082db1f721ffa1d0d03b030d0e5e1cb8d37071a35521cbc3a1072e34927abcf571145468e7889064a2b7068484650b58a1e1a748fe8485216a1194518c5fd0a9d286e2e58447078d25c60318970937f143439849bba37e42623edc9bb137e286c3438a268b0f01541c485870fb628c2826c229012e41328a1c6551b6144861f8918aa22f14b428e9002a21718346e350d9863e20ba623c4950922311a850c15f0959221e21688869897311c2488c4aa0fb09546494ef98cd21b7c77c4c939926067a838c58f0dee174a823c56b0bb2153a72ec0511cb9410e289910a8f5b11dc01387aca07b14941c15039862a1aca534ca691039190e2f68642a06710b431280cd043e45d2582c6251609190e21685010c8540c61f08340a05714748054a978192148c54b500d8a020d02805c443101d401e1988ddca003069478a467d8e6e0c4433e4fff8a261cc27fec6630bae19927d5c7351dd51ebe06a80d3002e051c3d742938b9a00c60f1803103b90a3e149828f05fd0026084804d00113e8e1258a7a9e9f090c7df48758abe007c43a82511e9d1eb608487ac9ea316347a84dbb8d86091414e4bb18a7205945d847058a221a7439991df0c0617dc396870505c616cc6dd854e9f23171c7c843e781360f9c3ad4f8b8e0e000c3864f838aca158c3944a9f80422a7a75bc39f1d6d3df610382031ce13d86084828102653d5e45a850511593d0619682f3048a2a22563d00d16f50a1e180828684af0c0412b49af8e7a26ba41dc7131075281e0028a0694cb1ce45634a038a22280a4f0c39514c90e6e1cd89e08b5315e42d44ee98b923ba2415c50910552ae62888ab8961714247be453b862a14ea27ac56516150fb61f684f49e7f18048034ec587663b12704cf271c1108763e4821c9e4b1c448904287854e0a1a12bc31d04ad0a1618082849e330c2c7a04d9d86163672774c2cb20713ae6167915a9d6b0b1488b4ea7859641c233bc2450ced3a161568a9689a745540ca421f863e134c26a8419043e1fbc16d8ffc9cf328e43ff4e2f862e18547c14e27816a41f26eec7112285141e283914e9bab0c5c73c4dcb8602461a6c9c165090d36263258230985b140451e448d858a12323d4c7a90a7130ae39e8e14906b157c334847704aa324c41a4bf58a02422a5ddc21b19192b663e090c4887b0c2c2f6843d1bed2b461b584868deb14242318d8d0dea12aa567c2a7067d2876064852314392b2e16190329593111429c4ac78a1a385422586091f452b0e6168c2a891b05142464ab98d3a3632559c37f09592aae3a58de2952f410c19f4a9185c20a62547c4231f1529e604381a303b528be3558f189117109c216888a8a3f029c46642f5945e00a207bc51f061a0bd407b8faa8f4f13b427984a68a3f29e41958d9315720cac186834b01ee36fc105827503d2408c2b58a791512147c3d3818b0eb9147e04b820b04ea15ac38f81e90bae192428f907b22f12a26119816104592a0630a874294ff0c944ed47a79bfa018487e40f783d229e4186832b01ee40f43d382fe81ef) (ReplayFast.packedGroup 6 0x1ad42a5837ea49f0b4c88d824d061e3ca40f281e316c6082c61d8a73040602ec1a282ff002a493c92d928b9be6380c256524f828a3a9492752898cc63ff431b4ae79bc22b9a81bc2d31b7a40dc2e8908d0ae648ba943d22f0e1515be10a856f041d4a1616c825aa50711745b15281a24a184a898c4f122620bfa93fc0c913e1031e21780c71c2e259a063c0c7178d49f6917915d20bd49ee0a58d17051d45b66f986f70b2645b4256513f8b8644fa93cc309120549de1bc83c4a4a7181c2a2854320024952926c3a9073a2cda906c0cd1731413e293813f0741000e001890487b70d041ed88029cf339e46c14a2f8a2228ba7c4c4df1f11054e0a9814b248d407e09490d49f5b0f3c7154c2183da153a543c2cd2419274e1e283c30cae3d2410980391bf125be3198f3e92af0c4c7d648d18842224a44dc59b0b1e0f12001c00310cd207653982148f6b226c312887284f7118c25380671c85037e231827a800714ac0ca80df08c6000c13dc13f12de46fc0d5cfe301223dca0cdc31d12ad03c62c884ac81bf14ac0ca80df000603c453e827b03361c4449284fd068220243b081aa833746341a08801101221043b0819a84f729f413d40f181be14ac078874b05be46341a08801108224ec49e8a87124903c600187b501be10bc929918d0682200c3b980f08f6b1ed440e84c1123e087c46a481d9266087c46c47b581be000c13dd253231a1ed206fc52b032a49348cc834110022104001831302de037c13d81e906623c9c8118f110466412c2f2860b229e24f213dd19906824934404876110022104001819b0e2206ae19f8313054a407c4e9419b833624e426089228337207484588d90cfe235208cc939055623ca06fc52710121d842178003049607dc295845b04f62344198904f0e9604fc1d08c61003206ac0928c731842042408c80df0f1e066a468c52b085e116c13d800306260cfc15288d1203f3fec197901f2165234693b821f11a149de49982ab11dd49362958195000646641a088030ee610bc926908901e246643dac34110121d843da524d8682200c3b9842f00064934078c3311e2e0b3c09f80c32076031409280f102d1493646e922b843e24da574cae9098222b451f88d495d3236451f88b293a724ec15588f491a3236415588d091f722dc51f88dc8f6b237440e893c8f33144c8cb44179272131448743c98a360f2421084168007000c43343df91f613044804003920a14ac0ca852702de000c29588e913a6118c9268711062e144427c813f0f3225bc2cd87b50e96182c1ef8ae90e611ed691587b4a49b493493ac501127949361a08801108224f4883c7fb1275375656788f493a7000c3e2c93b051313044924003885e14ac0ca80030f8a13ec27f84fd05120c5c293816f124a441c48e428989f6149c0b7918d2322118c0a6924d1baa0a2487047c5800623a428d83410ffe20243f48761159e49d447a86c9065e42cc0a887c51d2203141008f1f08d20dc41bb8fdb13a6106c4dc854f05e6188c2f15275927a0d044048761159e20044208505124a118c3e288f4a4e7109c42b51e3a3c6218a001c00310cd49c645a88a3116649867e08dd99bb24032925c50112053e4e27e88fa800714ac0ca842f00052e6e6ea9156800749c423180030a4e05bc126852b24963e4c09f921512de46fc859859b1ee61d1c1bf91030022002c5cd92609f2749c4231852702de04fc90a896f237e1b147b9837f0022002c7c992618a56115c05d8b62a49705bc3058511062e49ac398813f07be2ba25cdc50f23ea13e473e83e317353e4e287924d1bab1b1492543df862e0cc41ef8dd51f26288406152458e660b7a6b3c37f01f345c40b440038a5611742178003027e49148ab91bf08c63dcc2cd921524c2030c3a5854706622d4c2e980f90752359a922c0031129485609f852712de485425450678ad2174a001c42f0a5611749388463248a04fc4b791bf0d8a000c4b9906701f1401e0f49006a4e3244425f8924a4df33845e780e9165549b62e1865e944300dc6e648959442244243bc877112949ae30591dea4d310e46e95267860a24f2932c3610785498e00e87d8a4af00cc6da40038006359c1ce83a91a623ee45a95245827e1d2418b9244912b495c44a4a21898a12fc5105261a1661b42863c171218d48a6234861293a70c5c34d922892bf131425f89d314aa257a4e8c95914aa274292fce7702d1491e92380af002d45ce2168421111d3cde18090d897db0b2c79b4b998a3a45ca5a8cb9916a203945f6525d9be6078289dcb49169a18ec5a549eb848e3efa4f4ce0712862f1a4dac5dd22751f9e3f3895e9367054c0a58016928f03244a349b1936226cc4fc868713d126c64f589b50cfe26c23fec0a50ff9496e8e88e050919496644f84c111313c7e26f8f1ea4af227434388788c27184c300854ea48f491c00b52558c6e1972929c69f1b3d3f3610085e281f318cc07c8d6884bb001412e4f7f8cae08521cdcfcd07363dfc68e45c58b7217142a743a186620e82928c4690955493e3bb870895d31c44293846322ae46fc34a84f90b361b444de90b3079e2ba2922d157248a1f4a1cbc4b709f10e2e1cb838a97372d4c5f780e5173549367ef8f3ea497118c870922f24930d8c8fa52479a2e2a4a922c6110bfe48ba8d1c6c922b945867028edf1b65))) (q (q (ReplayFast.packedGroup 6 0x2884052818b128e10cc0368091236e03b24afce051ee60a7a219c4330ca6082c85549479442000c539810d0e760d14063805b061e251c016809102ba058c8878dc3049a4a2c00a81eb227e0bfc71991b7152a12b4817915c928f288408680c713a2251c4af49d194e64a2c0b48a791d763aba4afc00303161cec506805b025e46dc4af89d0928f173c8dc8946952b02040488f731b2e1fd449d49cf89be137478f8f73095104360018345018e016c187852b11f6273c51080b7015e02443d18a95021a2aa61bc81bd00d5043654a8091015e02dc3d18169248e05c4086905f053a0a643a1889b0d961c442a78f7d0b92079254ac091015e02dc3d1816915060de483591710782226c72781a1203a3cfc7208a9a950702dc923928b03b60014512c20306ad288647d809116c5273e001805b031646644d0c3410ffe361c574494787820f1401c85c906dd052e0a58f4e9287367c3a148fb80b6225243dc1c50aed1dc654185768de3058c7a792468cef1b2c33b457783c6419c0ed4433861e05140b480351cee37e400a81a102590fde0f181db0ad23b521f3cf8d1219045654a848880b7000c187805b21fe045218dcdc71442084208ac05b00060c3c2958a2506360b7c08a834b05da10cc305821514e61734857870b08ae380c04890f4863710cc2e6805b00060c3c08a834b05da10cc512870b22921b1410a831b139e29cc0e28091227903b633780ed0de21dc218dc0030a56016c1878115031610cc385870d22923dec2b986650cba0d2c176821507ce107418d82f105de289422b84db07ee38ac6eb8463090e058c2bb466f8192032c4a44577871646ec2bb8b9912b115de06589a08867016c001852b022a10cc187818b01ba18cc5128dbd0ba240dc0488f3f08b62d8c0f18a731c0510ce217852b08ba016c67042d381ee1c3208ac2d5000503de1df83c50066472a06bcf39094d016e001805b0aee03dc06b832b03d20c3c16985d11b5e024485581e3000a08a40dd80611e7e36dc2a7922f05fe19bc38440f781ae17442198091000a42aa06bc32b03d21cfc1878dfd157e166416980d71b5218b42308715016e02bc3d181b9012205a41ab924681af2afc6fe859905a60cac07b81e90e6e1cfc18780d71b52369c3168a890e2a08440e58c33022920f606e818b00051af628e88b68d6b137427484088aef016c001852b031603742e882d3012207940d281e31e52446c39b873f061e18cc2bb83791be6466c36481451fb62b2c6dd816904861ad4241924708b637122bbc3c3078a116c1f98f3f07e248bc10a84ad20d604e468b456f8a863bd2063c3490005016e12680030e7e0b4c02d832b018e062c219856f016e02bc5db87a303d22aa400b9161209a020425686f703c515be1878daf03160cac0f482d31b8e0164571860105fe48bc5db80f724b609243bb8da90e12072c87e4433865603dc0f482d30e6e1cfc187843314e63734007911b14f237c42e381b70bca185c014854d04923982219c32b03d20c3c6e3805915c615bc30b82ff0a9a175c89790fd04923d740e4813902d1031e19581e905a609341878dfd157e16640dc80c7086602dc05792470f460d5c89281690c26072478a443383d22b8c2308a930346449400b40c783d230cc55f832b01ee0b4c12687370e7e0c3c06b81150b8e072c0638f14822b446c6e180bb05fe00543bb912881af0cac0f4830f1b8e15bc063c6bd0c2d016e00182d3049a0c3c02d80c7022a015c0c5916510f62f4406b8e0b0ade366c107860102e6075c0e4922f091a1c243bb834505fd0456063805b010e02049238139022a1bdc2dd8ab2822b10cc063808700b60204923813908d6000c0c582d30e7e14ac0b1811504864a2c0ee820b0c66117421789e88867031c0b180c7010e016c0409247027211ac001818b05a61cdc39f830f091e14ac08a82f3048e090c10a856f251617943008613245e15dc38484ab0c66117421786790a2e30e441e92750a5a3e54219483d97a62e9c41e8bb88867250c70b8946818f000c849805b00060b4c39f852b018e1bf437b85c70b764a0c05b80af0f4605a478f820108ba1e8c001818b0e6e1cfc2198e430a2e18cc21788d50a02236c70b893491ab14b43ff86f19b0e23ea219c36d0802184c851912d0259031e169824d061e3ca40f281e32236069406380af04061e8c0b4834506ae491c09681bd00d23e3c25684ed24f90d5e0b88bac818f1cfc941405b80061cdc39f830f00b6171c37881d7018e45a47b78212818f016c37881d70b761bdc001873f086614ac22f873723220c3c0c58087010237e41ab837f018e12b44a4812f24fd1bc6001818b01ba14ac001873f08be2d8c539805b0dee10cc12686f11b2e12b2378c003068a2d8c539818b0e6e4644169873f061e04bc0a28157027245b478d81db01fa080c17f82491c9a031c93f894880b7000c849800305a614ac88d873f08be493c02d816302ba235436486f1237a423246ac4630e123c7c3508ad080b7000c1a2852b00061cfc22f924f01020b4c187816302ba016c0d0905304de08f4945405b800614ac39f845f249e0c3c169815d223602040c5824d0e6e016c6e1910f002a07ac17f91a30e124a342b58dac80b723542a181a50ade016c1798f5a91ab4a3491781ed042a39bc06388d5097e234a946c709095a) (ReplayFast.packedGroup 6 0x237a123c003005e00dc18d834900b248dc0c5832b03d2016c187852b0e86377438f923f08b610bc5db820f049236a487e81cb1a0e24ea01bc003069200bc02c923703d2016c187852b1bfa2afc2cc84610c721cec328864d0c921bc46e38ff5042229cc01b81c905b6091c89b8673085e46442478caf19ae1b9428d852d10020f9c1c283c70b5e1c8485243e786fe0dac1cd83e688c300bc0018dfd00b248dc19581e900b60c3c29587431bba36a4124912308c11b9637286eb1ad51cc60e180ba8793256c1a087ff0fd20f244ae431b83d20c3c18d46f1865607a46ee86f10c561d0a378c32b03d20c3c73082ff0c5a19247fa45a18c1a2a0202cc02900b2179461d45558d0a2582219c4631c61068e2b190e882a70ddc2c784ac818f46340638340829311a453540ed8a8e36aa063c80110821ffc6c3918d0b420522017c003212600ba05dc6cd053d019623486d0805f0194048802f00ca03b423180c70006016c05d873b0c1a444c040815d02c61bc4923928b1036255c7df913f226d02ee017806501da118c001805b061e14ac0c58087010205740b192471bf6206c78b8fbf06c60bcc89b845d085e1854319821103ae27a2017c06501da031c017809102ba118c0438163017613741d340bb92be3e3a017c06501da031c02d80bb005d05263fd88d88177118c0488087010205740b1928b227e0dac243848b0aaa3c7c035c59b220500be076806b0a220194231802f0122058c24384890d4e0daa017c033005e121a035c05b0a561d0a032c0ed00060d14063805b061e14ac032806b0176183416d911302a6251c36586cd053a153c10a8f3f015e19340b48feb1bfd02ee3a18d9f0c2a444c0a989470d9a25bc4de406b81da01942878463018e000c02d852b00d61cec16d8433034619640f18f291be602ec1f980af0f46121470f84ac81770194295800300b6031c076806b034619647948447083a1834219873b068a0c3c10a81eb029202ea2d0ca3f12d625447e0896c8177016c05d41a38006031c295805b01da019403584330e760d145b180af02921e8c0b481291bfe04342e79276821b10bc05dd1ad017603e628084168177374c938406b88c60d14187806b16c6016422e814d06b6434c054905f0e8626f41bb85bd078501ae05b80af0f4605a46ff806b06f21dc2035c4ad00d61674881894280cb03b40018345018e016c187852b00ca02ec39d82db01f2173c85581e3000a068c0df81bd01fa49ec08686570ca20a743898e711f9a153a086c0fd000a42cc02d8b631efa464421787f511b21fd46e9896a81f303e422b8b6281f3051412682db01f206fc7028f8f095a13b43658c211ce103e616d9099053e078c0ed83f70532387c3298ba5040628148fe85e281770d14187810d0e86116c288830f16c6051407c8dc30c662aa40b481210176345c04d87130e62226c1bb85bd037e1682398c51113721cc42f189bc821b093422f8b630e8614440a280f91b86043425685110d961b344dc85770e6239c40f689bc81f3118c01c8035090d01960768003018e016c29580f90f4e1cec16d85cf03c63ca46f983c5083a01947c791bf0a2e464446a40659be6118c7528065094e071426e854b02ae1abc24447a791b60d14187845b16c6370c3a187110a2218cc3d38e7714e6288400a81eb0342082c17f87770e611e9e28884630912121c38f87a7078a16f44de910303da3a3c2f147a79be639b40f140f98a56115c06380f905b6000c219836b049a03b42318345061e2d8c6e1887b14e602ec329801503d62ac417f915d1b2e1ddc8fd84a68867002c0d190ab234a076a07cc003018e016c295845f0f4e2d8a076c43301f203b4378c145010e1bc2076c0f9086603b40018345018e016c29588cf088e1d0c319861522263cfc0a989470d961b342a785c91419233e07c843301da000c1a280c70a56051422e860d0cb2194416d911303c63cfc4a381bf150503e607c809111f503e621980ed0006031c02d80f9088e233c0b489a11b3e144c30a86331e7e274479485bd232d27468b890f7251612b41d881e29343000c0c5805b231a268246dc00b03462882467c143027228840d1924681f310cc0768003068a031c02d830f119e1cec32c8f2903c6183488989d11efe07ac3d180f92515233e076852b08b91fee46d87fb119d10ce0768003018e14ac53c9073028a0d14187845708b6196416d89d308663dfc1bb829d85e607b414e8a838d96153a33bc4690ced29e6076852b20e6000c07680c7061e14ac53c845b0cb246e44e94a799a3603b2512cea50951288685581db0b7a07124a3c29f128e0a72506c1a52155251e12181bd248d19860d086608ee337cc3b843e7921e21041f3487b94e6078c123854b03891e9e539824d068a21ec2a5810d048e163c2c987a714f2076c75d87430176080c6ee80150491091e1a2830f223642ac7948dc30176080c00a9162821b38143b840ed80060d14063805b061e043439d80ed0c1a444c4a380af0f46091c50686f181021bc2506c0030c1a444c4a380af0f463fd41a2830f02d223ec5f685cf025a289485542478c1a444c05787a313a202440408163248e3efc17982470422075c32f8ec32159274688980af0f4605a4541917103423ca475d8a9b1be62924256494796c6084c20280911e8903b6001810d018e)) (q (ReplayFast.packedGroup 6 0x2e9e27d8a2f20ea24b45a4c4b9121913ee8ce84fb20623b8227dc4fd124103e6433831f01f22e9c28b40f9863e087c8c4833d0f921f948068939068212ec8c8918d125a407c07c432fa01a24f210fc86709f60cbc46e821f11d2422449b44fb90ce13ec10f88dc89f713ec197885110c21ccc3588805175a24b227dc8dd065e23a45a4892d177613ec7d88733126d2eee49b85190d3e0b3c18f8b390e6642e48db882f17730c0c4664b498d6224da197cb4911b906b618982cf02de0cbc11e8ed3035a417c3634b4990ce2d2428b831f174d2d265a48866975b12cc44c4b4991d22d245d64bb7887247625d6d1891dc21f0c3cf893d119a3c6448e4b49863e2d244968ba7927a10bc4194b49a3123b843e487e5129a46341a04b418a3224b259cc7330a263ec2416cfe110592ba622883c695a311441e24abf8a1e4882416c405105a0d8c9134ab3801e002c0aa4aab9eba0c6417f4947955649344a34aab87320e8c1d28b3895532d241c98b40953700f41b54a9582ca44e46c940b18162404a548c5950a9d27463058ab101160b2c4e88db895031b4c881859b237d29fe2ee8c8694f3033c7ec4a7785c62a42121c24302423e62524c7330a2618242268683243e1ca2512c733065a477c1aa85f70c063d0417286c721d62a22510c4492051283647d89bc940f0c548f48aaa940b10142038365079a005a4f4c6972459274e35392488f43467c0bd47998c1e1e620fdc1e706961e840fd41eb846a07ac08f49d19e5207b434b909493430bac4b7c2f304822a224b6c08b0b9a3f9a4b5c2b7047a051471b4719802e37fc38c48db858a477c46d910492bb022c89e42d98d3e3f1416c895d18d5258678b82d892bb005408f42d983d20b6203fc07f1f911d4e3a98c2e823f047c092801685b33f1416c495b8a1212224a8d18b08fe19923c2cfd71bc5087653080cd0f0a08724a3cd27073e2d224a2c3170c224002130caaf04c1250e2cb890f9c0a08c247dc3c70b220f02102c20522f91ebe2af907c856b0ad484c43c988420f22161c2f305ca09ca149c7331009051e16181b705261ebc619814721e5236e30185f70d8d235639b8fb0919f115c33145a7863a20ba0a8c1510b4d222e0d381e490f710e491e483d8c5643323c3c62b0f0d209e06780d1002d0a8e1518c32903b346445d46438c4a190a407c5ef1eed1fee3fd9190857f1b2415f47fba2aa466215fc2bf213d1fd605388a08fdf181c810438b83ca2e941c547eb99b62eec5e347ab944a129a3d3ca61116d1e1e2da86628ee31aa481a47218a3e219a38cc511241d1c4e28d8712821b19bc086471389fe3b6a37ac5250de91bc6217888a8dd7181c93646e5885e45ca12ec26904b91b0e093917a8d631ccc91946738a36203a32bc73d21710ca61948c8e8b43158c8a14599860249e20cdc3210335145e001892c848b1b0c12244d58de6292202fc05f1d0501660718058843b0c0c10e44618642415a20cc56b104d0fe6182891a87ef10bc46843e7885a10844f2439b863e0e6a1e4c32724190e6e2f88c2c86970c7c8624349a462477a18dc45119690b667d38d9a84b70f3c8e24247a31249e435841c58f46018c25441a5839205a20b0c0910b9e091a086c873019a21aa02dc591094d00be06688708007219c02d8003005e0c3c88040c78c4a28aa02dc02f02c2016c001810d0316037418782d106960bb4899809103160b7c843926f015e0fe43d18f7b02d206940d080c7029a37fc70f906a821b000c187802f02c20b7c02d818b05a203741a582eb05da44cc0e2825b0c1a2ac4086425b81ba14ac22e926e838b05740b180811f7e491a0b0c02f02c2000c0c580dd05a2071412d80910b9e447c843820b03c9071606e852b08b6071215dce1d1fb9096e29591b708ae3382032c06509590716217866f17dd032e06580c91289058641e802f00060c3c0b0858d1cce18cc31b864f03da0b641084161800600bc02d830f05760b441a582ed0c6602dc8a2925302c2091c12d909c82c316640b0881d03890b660eb926e84b73b142cb9288816f36942ca8e4880c30ca4389403784a24812017c003005e07a4195818b006e018488590d1006e000c0178061221607a4295805b016e062c19582290c9a3594853824785a2078a030c52b0006016c0178037016e062c12390fd00c235942d08dc6848f14ac001805b005e00dc05b80c5246e062c19581e9061e188c11487430b421c446cf8dc7042219e42b9913305a202bc0cb87a31b523594359808100c6118c1fb84a920f60d6c1e084ed0a2e045c20e82ff0472091c26a88b711d210643f587ef0f561e1c12d82d902f9091e29688010f5622dc4749285173102de195830f1bfa2afc18d910b016e07a46d781b9048e3c4218dcdfd157e48dc0f4830f0e86369c2d08da91b3e371c10886b322660b440dc80af039237fc16dc7a302d1091e8929246806f000c017832b03d2016c187852b00b200dc15e81450e261cc4123831b13723ebc3a14247805e00dc0f48c32806f000c187802f00b248dc0f4832b2262062c02d8349006e031418d82470e76192430386530cae464487e8061247e459c5db876f041e29dc50381c91b9244dc8ae82db085e0f146838371079229fc5cc42dba32217940f491b71c7a0dfc1cd8e9309f2145c29688011082243c38c890d0d02) (ReplayFast.packedGroup 6 0xb3c198816f0a561d2489e91190b9a3fa438481e524820014338818107cb09740f7811e830314ac3a4892d066205bc0b49183103606046f78fd913a2194473e908113aa12cc50041c381120b3c05686a501be24b425c84b3121202442e881e5024b069c198816f000a09ac700826d0f0d037e167869681130b2c056818b0a561d1c198808920ee030c3698a19231e420c52381a901be1b8449d40df83961632061cf17209d02260568089168224b2044c2cb0662149c09f80c31e2e037c82790c922ee049404381a7011225cc25884690d5a435c0f24089811205a2056c711062a02b411e813d056e05047fd8e1903de070c08f86a885e712cc44442898d3e0b3c39990b6815b0f9405f80ad0d3e41dc13b892d062a12cc492905917f604a475c8a470742470c179828887cb02b434f9077062a3ffc1f2905917f63a1c52383a107fe27446f743e584ee13ec4964277859e149c09f8f17074204948738274815b0f9405686d314320b2c19890dd0d5609dc8c78e3b0c06291c1798a888d2f0cc4293813f01863c5c1d08125010e460a1f2c18b0a561d2c056892d05960f9413fc6d30a561b9422d8d6f04fe37d42488d4c87cb0c54289872d0d2e1e6439785fd0a9e06ec16588050e220cc40b7852b07ca09fc3788091141e208c0f0826d04be1e1e17f81ef1bde05a213fc6d31ade3294686827f11e90f9634b87990bfa153c0dd851305961c4422e83e50122283c50381e104da05a2095cc61092a35ba056c527027e3c5c1d081250596021c0b4408583de033c1e680ad01450106059801706ca04ac04280408ee3078c0f281b901fa1e1c0f18017205a45e40dd8e6103e211b43b847998a8615143cc426184c22abc4f08a62948f2e9c81d42cd837616ec0f1408f859a1734226808f03c63fa41e245e98d2609ac2f4488b89be3e7a3c3c08511151636118822d0b1a07c22f4ce012049170622387871fc217042f44a3981721022507c5bd0b92153a503c16f2181279e0d390df22f91aa6198816f1cc21aa413940d581aa034c198816f03ca078c11081a722f1019603284a8858f0c3416344159a9a2fbc20a8d6893a307bc549499b885a24da4cbc5470a861b624c6c27f11dd24d605a9044816302c44964915a48622bc93489148c87173c1e240b191ba02c427f83c91b5502c6058818f0c8623746d580b1123a479449a4985885e478a49ac51d10ce4144447cd870ffe0cba0b0c7ab02c1190e058818f1b562374321888f232228bc8cc488f948e39e4447464381f223746d5852b126a190c4a6901f0e860374378845d019a2fba321c0030c8524d60588dab11ba152c5178db7126a130473c8a1e926b39e451547b38982218a358c865196a24d2321d18d148e190a10fcf2f0a9d07b63128966816307b446e80f90162135c45740b183da02c448a41ed81621ecc46e80f9043e261445b81ed246a000a0f6c6b103d9261648e84d7114d1fbe16786a514e204a42e5808d08a2475482d84a50789087e6d588dd043e135e27f83c8843f36ac10f88dd0162135c19383f914723d4a3d5cdf30f55135e5178a0e843f02c41ef8a2f13ce36ac47c821d87922372091c901098a23da058c92d120a048c85187b3167236ac46e8f17129a02c40f6ca692476266a058c3130a2e18347c280b501621fbc68b844d03da050c10f922f190d048e6108dab0f66237407c852b02461d1c26b821d028a0adc6dc812902d2022c0ca44d78626145c226860d1f0a281c570421d843a135c231850f0252407c2448679019a29848ba87811b0e109c42087c121160d2c4c244d794c246241938d870f820d2c26b833b1191135e4c684c1132d08760b684d70a0223cc10e88ca824714ac0918db913a2145a6dcca611b0e1f041a5898f933213044c74db789fa24926d7c097002d30866d588dd1b5e30841ef4daf8a56048c1ef4c21a496407c19380cd18422e6210fc21f0a2d36ae07c88b69a37140445a42db811a0b6a3d9c92d126e237407c87b3206622da4f1cbb915311ece46e80f9114e1ecc4f189e71cf1278e51789e31cf11ece07c88dd0f66229c68d894d231a39e265ac4431ba51ece3d9892711ba32d43d9903311f91ece46e8cb51b561ecc8198327126a24cc1828a3906751ece47f88dd0f66240a6d5ccb51b5636b449984c1145e247a6d6d03311b936ae47f8cb511ba346e5178f931cf132d607c88af01f2237465a88a7116222d428d842d0a020c1486c4cb581f228bc801484d861a213475c4c8f8966145a643c2011e3e12b420383770c2531ae092816898772a1c617c95d01163a947f147ed86421fb2616c0f90ea10f861f08d1893bf0adc0a286cd053e167c256484d85d644422a5c51311a90cde2a58336849319d4124403183ba00c48b7464390ca213432188608b83111c2e049dd93ba12ec25c89de9843109c47b40f981f2373a5e8c4b3097624825ddc901097623f25d3c17f1dc503e60c480f8843f02d430691b31c4d048e18a821e82233b8c09181111035281e33281ed0b1a18da44cc5130c2a281a144c0a31bdd087e3558805217a1d2a07cc8dd11d20a2407c821f113e12ec260892d145e2262144c2890a2e087c5a0c4bb127513ee2598924851303e410f8ba705120c7c8ce842f175a13ec4178a2f16812eb627f8918974f03e410f8ba705130a2451784bb1259))))) (q (q (q (ReplayFast.packedGroup 6 0x477208cc2770159034616781290d4a0b0c06881b91f2e08b41758eb881fb437473582eb047e3e944b74041815a033c07e8123119a0c0c04780ad008204642808141125223c40988d9914aa1e0420e84b910822434403915b1231050604780ad01fa048c466804102320c0c190833b1b0e36040978176823324e425d892a80830c0c190851d1e2e05dc09781431b0211843c08d871082046419d88071232021402040fd815a03f40478a2f028105de0458fe28247023c056818f0a3a04a4165808b019e22fc4758bbb064a28bc0b48903025e05ec3c081231082435440388f88283033c04582cb0e220c5440290dd1c76192432986030da60bac53c877081fb023c056818f025214ac165808b01fa09040678177064205040b4812f233e36020a0c321030240fc6c040cf859608f40db90f10282457c00b80cf03de30ca0bbd24b0a3a0a240bb852d083a27740b4812f05320acc41f8d8702f60c944e284bb13910ace1858807092e456c4f2429993e612ec4fc41778ffe20040bb8d8710820a6424b89c71b3227ba14cc9f30262272a144c97f097625ea120c18f0e96201207ec0ad01160b2c0478129145e25ac0b4812f01fa0c846c08d8715b2060682e88ca81fb02b40c7808f145e05dc231851d0252492c296818112060c2c07e881b07cd03f633c871b107e361c07e418192fe25f42628e5512ee43544bc41778a3a1ffc6c38d8101fb05ec19288ea815b0604044852b247202b42958089011e06040bb892d0a3a03f40ca81290d4a070c29687fb045f12e47a191ba83871b947a186f081fb022429586271002210404781810d4a02b409481c3056603f44c041c3815a14ac044808f030205dc49687ff1b0e366440081c312e905de1678129129a29c42e88091032a05dc0b4881f094a116c1e24181811214ac31380890a560654056927503020cac18680ad058e24b414c88cd0596147404781290a5a12ec20e8289107e24e48e9830b0cf21c748418273058617940d482411e22197c0e5822e8513361c1448d9913b50b1e056927505321474296808f02520fdc86a89848533233428e87ff1002361c4208299125a366414488eb015a49d4163428985960a22163c0ad011e0c3449e91d30cf23cc447a4299919a02b493a808f08c6200442080ad025224f440391d30cf2206c48e4289847a0cb40db90f102820a648af8017025e07bc877817883872104479849711dd06060c080ad811e022429584d3015a39d40ca40ad811e14741448a2f125a070c83a80ac8513023c517892d0ffe361c6cc853b11e9070e37284bb175a14b207ec9f7092e27f2047c8cd0386023c07e82890f8903f607e8925027724dc27e8303085a2a6207ec925011e03f449b84fd027609de0c7890482771474044852b10ce110c2968803104a065434f82cf21621cdc2f286450b461c3207ec3df031e0cac07e84c1126503f63d984fd0112110c88b87ff1b0e13ec496813b219623d206fc5c50e11023e4668089116e24f449282770f8a147406f84b3097e0b1c433891101fa023c3f091da81fb172c228808d078e0f141678f1706f203f482042c7903e215447e88f71e2e02342e58ad106f203f416488f884ef24f406f918d04ee063c48283211b2224da13fc67923b909de339886081fb02140a7801681bf037c16581c3231a22545e88091125a3c5c13f85cf03c607940dc81a7002e07bc13b82cb112a02442e781e30372079407e8ee9061a0cac12e902302d22fd409780c5085e27c213fc0e301be0606044852b0e860b1c0ca40df919a070c28e827f103e037c49684b3123e402c49140df838609fc40f918d0302037c28e900b126d09fe8c682778f6224120e1c089116d06160cd833c83031b24790413b836e212202bc0570eb9049625988c481bf1dfc47940d58a02232a061c7f5230a24fa044c189011102b625d8b4881132b0416580ad0112062c198816f0a5603540ae809102c6021c12680c301be070c538907f04ea0b0c28a81d703921c34384822d045e1d240c2862b136a18a480d40df925a14ac22b87470da60fdc09540d58596022429580d520ee030c06f81250e1a1c1c8ee85cd1f0229c422b91a90dca35346b68d3116a6012c75b4125a0ee030c16580ad03160cc40b7852b0e9244f488c85cd1fd207941f280c3125a02fc1989183058605a41198def0ca2028c1e28b63238646a413082f281bf062c83b80c3125a0b2c04480ad066214ac3a386d3143209fc0949083231e291c16181a917e903561658089015a14ac06a80df0d461a4c352892d0a2a04ec09281e50ba23a2c2dd854f04ee173422b8157030109de16583310a56460c0b4883b140e45f45fa8f390dca116c2ee8414824b0b2c092413b8d4a1a8c198816f0dfa0b340f280050bd10356165827701aa04a450c40d58596022413b80ad031614ac3a3892d04fe02fc8c18169107a421c09d838301aa173c22b92170976223213bc13f18d6030a06ac0ad031614ac3a382cb011202fc0f2800504d60354843886683031b94095408981120b3c056818b066214ac0e1827720ee06040ae816304ea075c0e4870d0e121d24161822f045a18ac784903a830309dc49682cf0db614ac0c091dd1f161c3438385cd196e3e0477686f108ba35a46b68b531a9a160c25984cd10ea3184639817f039608c20c0d07704ee) (q (ReplayFast.packedGroup 6 0x51c03f80d511ae48ec46340d580fe03540a340a982e602a206ac0d5206622e206acd190f82003c042cd870f4e237203fc937028e01fc28e8041010a230c45d816d1ca9021628e8d190f921f9472a891c80ff051c020807f010a035445d812382da360a042cd190f86210424b893c80ff04940918085125a01fc0ff8239927608be262891083ff02341ad844921aa0f041bc8dfe80ff010434e86c3010a118c55c89d31bfe06bc03f4123824a12ec25c893b024624420b6c3010fd904ee19380cd084e2e62092c905028e04ec0208125118a12fc4c7816d118107ee4b688f4824b04941f081e78e2624720e1c8e103030f843894125919a2494190919f024a2984260832111ba0c0c19e87c31082141449d8a49127904ee46689250276051a0b6c08d0b962ba47128fb6828f003c45b413f825a05c4756411196d609545cb40cf87ea218a054c50f09f20f3455f400f83160444007892d019e060402080a902da149c09f8e4308c612a40b787110a2238ac0a390b304864854031809f0e31051e293813f1c86118c2548511150212242428127024238947dc83a11e461eac0b281e0815304440c0816d0312003c496813f019e149c1a48ab9024e04841d080a88223033c00781110a1e01044968527027e118c2548e43028e42cc121921500c60d6c869814d157e09f47928e1f079a44d20a3c0cf001e24b4293813f1c86118c25481110a1e06040b78a8100ee05348fa8e2b242a3dcc73e83e316c50446496850f02de149c09f84630952390c5cd8715079638aa007c00f085e062408888d1001f23345a0818b0222003c28c80cf008223a40c08147127a06e643d891c828f0c1c28c873311b6247448288f509fe169a088c18b030210bc00780cf120a2d048f3893d10660c74088814711e9003e007817503023744466893703fe24720c0c18910cd05ee390889282db233448e87bf127905064668937201624f2007c18b031202a45a080cf0312003c47a813d0486219c28c88cd126e402c49e869d0d860e84273816c826b30e42498cc8801f003c5a0412b98be124c6a5400f8316062400780a991ba24149158866801f033c092818b04f20104295817b0e920c640a086910d42003c09a82d7031614ac3a4833104f2123c0c480cf01520e840c3812108ce04ac8c140a9831614ac3a4833104f2123c0c480cf02de010427380a902d204ae8698acd0de204ac9208fb4815313ac27483190a1e02a42418aab1cc207bc30c8a38826b3f1c198816f026a057c0ae87771cc243842dd81e4801f033c35086910662143c0c4816f008214ac006800f0016049c1b28777157e42a473084ef204a18648348401005a11742e292650b36449a0a0c0cf0312010436181410302033c2878189008214ac40d848502ca38941ad845d0de247ca0bdc0cf03120494020869d0d8605040bd818189ce119c1d0417b819e1a740b6c50f090a0d6c0a8c4b912210506361818b02fe057c0ab8def13a2122c7a181c31c4a0fcc63980371a120a9c25c88f6824b010447441238d3a0234510835b089223ec30790b482330b040b440d1863a461a067c9251b9e033c08880f9060213f40c4851b01a1044618f88dc81a3034441740cf8312062c259892d027e033c08881190d920f7a08cc2c11f850446020818909fa12cc49688e9019e219c1a088090ec20cfc15681511275033e0ba8dd10082146c27e80cf0f921f9407ec52d01a310bc43340cf9baa23a2058c62f1c7102b655991cd1bb60302047c1f10bc5010608880fd049602b402080b101f2033c61d808e819f092c02080b101f203f406880cf097202b42958749011e1a948ee8958819f092c02080b10966034406780fd015a03e446e88ad210a43740cb85e503f6229a088c24b008203e43a880d1831e092c02080cf01fa02b4058851901f20344088884d011104461258041016212cc07e80f91159033e07e824b019d03f607e824b008202b40588111231a464409486a5045d044608880fd0496010446e83270162046425c84b3127a0c2c4828a99073628f4423841d124a2444905891c8233092c056804101620c3408c823d1d7213ea08cc0ad0496010405884b30232213449241198496010405884b3061a044407e80ad11ba24948428eb9032e08e40c781e7064e05b4358870f06161d3c3dc87810f3a36648028d9d10fd0446056824b008202c407c852b022204640928a87185e065208cc11101fa092c0568041016214ac3a481250d4a12e48ee89868223092c02080ad0162044442681248223010446e818f10de32d44ca40fd81a203f408884fd02322332088c24b008202c40688111096603f408cc24b0082237419380b10a3224940bb812f02f6361c3e0834b12090446056869f04960b3c02080b1097212cc08882930e6642e44c141118496010405884b30972034446288c7117e23044f1843720ea230a07ec24b008230b4068c24b015a0b3c02080b1091e2354272854b0e6e42c434f87110e0e1c342e385cd0c5e186c2a685db06521b62067c04101f22282056c24b00822d04058408f896622b2044c8b51162402c4254041811222dc0478129011214ac28e80ad00820b3c352908502ee05740d480cf025e0b3406881191b02361c3ff812301fa0554088919114e214b42e8841d204d048e352818f145e25343f78a710e92) (ReplayFast.packedGroup 6 0x3a0c0c867035632d442184fd030212ec492807f127a447449d41ab90ce2374622891c8333000c03f41818a2e01fa0bcd0cb20da27320a8c0c91ec6432a09dc2c50d8e1c2a088c11102f1048e1ff8a928223124c20d40c5822231ca046c18f120a01fc091813b011a13fc48e89351b6d0236091813b08a202340e1818900fe24ec45b81510b960d340c080c5123a02d4787810504522572062c4210e2645d440080c50f7a1ff40824181838624ec0cc893d031206ac45b413b8386060449d81b9033204ea0e1c18f120a070c091822f00fe2fb447441c3855a0c04091822f08a2023428d818900fe22dc19083391fe603143e481050fca02d40f341b980fe062428d81990246063c482893d122222dc28084270a5a200440488410ec2422c8a792030cf2179455081fb054e23a20ccc12300fe182c92287330636022c4ae82d70b9a38141c589108247063c482893703320604091927503320604091807f09fe14ac48e8d9f05be0a346db4199833224da0d5ca6911b906660c081990356147472a8801108211bc49e41ab833206040d5888711cd06ae0cc81811b5a01fc189851d085a24f448e83051bee02d42f28da2833306040cc81ab151e23720d5c8e90a5606ac3a5880517a201fc4b0892c83570b6403f419980fe247418b80b50c2a368c6d64181831222da054c0a9157d051e2878a048283479c8fb41378a122ec208bc16f200d044e089824881fb1d640d540ef85da0a72053c3130cc102262af8c92804f009c3d7407f919a051c09b807f011214740dc851d05922162044c00f02820224223807f061614048ad88450fca04dc0a3851d01f901fe077893d0282022403f800f0a221cec7de85f706221cb435386950a9e16d409b814710ce147448e84ff014e03241ed40ef811201fc8f2893c8113051c0448137126e40ac4334089927a01040078471028e05041c281370112147443388e9126e247472a880110061e7c3b980ee8113003c0a0835b026e144404481470082219c49d88e9126e0c1c52588dd030224b423190d5029a364c08b81570cf2066447a8731137a17f41e5840904fa43ca0ccc2a90476096486541819682022603f800f22aa05040a38089030247b433c86910e7e147449e850110f6474c41f8d87147e23742e0891c8303051c044807f001e45540e14141826e01040c0819910ae237c0a09261121905060cc807f001e06040a3851d026e215c43d89070a02050402082d50e7e17343858de10e1a43b47c886790b3a474c7f0883f1ef2361c51f88d2833306042808137028e1474020823903322004420910711d108e60c08501028204dc0a3851d00fe0b5439f8f8b0cf2474c42287e5033314b421f9272830305040c0841700fe0b4409b800f008214ac188873b23ca14443968fbd0d2a3f5c2db90ed0832233a0c0c07f001e455449e4141826e051c28e81990302066438b8137028e147421e814110c108765638c72833324440cc84c51275066603f800f028e04dc28e9155028221920c0c90b2016215a007c8cd124a003c0c08199043a37642824199808208e20c0c00f0331058674a84ac801f0604007807f23da058433c84fd026e0874185871b108a1f941978866843b058449e41ed83da2522007c161001e02240e1c51d0281022609b8866801f04dc0b0800f0d7a02220b0c07f038613f40b0821d098209048f2873b06222464934910111b1090627e807f0622438c8f288dd24d2247210ec161026e070c03f91e50e760c4427e88590792440442741618302070c10e84c1001e22cc259807f23ca0c4416a909f23da438c3358241057e1b147eb91eb09be13740b04241801e24544a041c38982070c49d42398982239210ec137001e212a0e1c18109fa04dc03f82d510ce051c11c81c3048210e4121821d1239090e25989268483374c46b423980fe13f465a8737062243fc46e421d8e6e0c4433e86830e5e17f42dc928683ff37cc0ef41c380fe1cdc18890fe833304dc92c4181897e244209bc18f00fd03be21c80a70bde04dc07980ef0332011454f417d902216a20b6c56b0d5d05462e58ae8826f10dc1ee8e5480ff01fc48241259abe349c1ec8b9281ab04dc121407f828e147403f80c5064205f46c387c10082454440e407f801e14ac0ca890502a2003c0ff807f024a14ac06a808d08a205b40e18181123a464410e4181801e06020b6c00f02d9070e28887050e66477c1a4908111360d5430185f70a520e0c1738ea3228d03560a881ff00fe0354092416d8082146c11c88b681ab035446e84d71239054603f8151024a07fc0b6800f0302247438983e11199060628d88a111560b2445a416d88a2023408291cd02da060400788b70482079a0c0c00f116e01040e188ba82db114404690810e660d245d0909a82a3049403f81ff01aa060412a919102a224b492d816d122106068d88181235d095628887050e66477c34e8a250692265c1aa82e105ca2a242328f6c81ab003c28d804101aa228a11cc8dd11d224ec0668e8482772374488893d0a0204ea0ffc12500fe11340ff808d0c6107fe0ff823884830c844048761221a346446441ff824a01fc0a391e702a224b492d891124ea05b628e804111d205b4213852c82db20243b08acf1a3222f206ac8a90972131421388af11660d2492d8d1b114a2a8c296407f920a))) (q (q (ReplayFast.packedGroup 6 0x10746f081930322063434686db01ee24b47c09241061605a4036807f1f0e244419280c3096a0b4c09888ec8187030c42580f30ee61f1c45384b512a62b3c4a5430b82c600ec0f040f7828201fc28687330d1a03dc91786c50bee378c17285e309de12a47648d6685a70b4c627838918ad0b4e14983931899030e061884a848b1ccc07b8662828304ec03f873301ee113c2e5830b0282196c2fb82d721f61c3438582d305360ce20c0c51f1225050607b87330c12050432d413b830217dc3018733027601fc28681810e6619542d98fd713fe0912130c2611221087e5c381e7873a24420c0c73301ee41920a0c5b30b7e03dc399904320de1a3c172821e81ef01fc1ef86090c06079c18580f702823b441b3832707be173439983e10e4e06021f0c5cd0e6614344db915881ef0f7c30483e107ca1a7434780f71fad0f960b3865687c30f7c30185cd03ce1ccc18583c5078e2e842fa800b0d1e378409b919287bf1ccc2e681e70cc90c261848910864f0bac48841e78c9601fc22584531f0e113c74483270e6643e41ef869b06ce2af432781e71c0a3b0c762800b1f8e077a0f3c1e715750f7e3258fab00fd0f767a291d687b71bec25541ad86de463c0d6430586d632a41b442999b1e15c4720847b07960daa116c8191d51079e1c48393197906b641e81e682031ce455b406380c62e82068c0d112421a1c49c40d181a2064c14c40d1853204040c680d08203270c4d88305053206446ca887881ff07a407f81011b1206b4116423385c208ca1e4c0a105fd0e6e0f78fd9014608b46d38da914fd0e2e4a18ec886ab07947d481da869724e434289228693151c8d543419dfe31d219dcce30c7a3392196c50d00fd0a8e19682a2864f0c9c48343398e7a113c2e583bf0e1637848e740f78b96113c2cb859501ee26ba19ac47f234d0cc61959218865f1614755432b961600f48f74325864a30441ce8c18864f147c42b432587260e24609431f86ce462c27b429d88ea0a7218ed10f24bd0c6e3078a30863300cc72943118f220da40198168861b18e4001c74900064452185c52503850ae63a2833305721c22184c309074a0e8c1c78b4286132aa41d483951a850c1e6238d02860712442498c6485f30adc72242f785f23dc217acfa106d2363c7ff42f383222182175d1ff073e0e5465c42dfa2960e541d48cca85b312747b384f885ab1bbc12a416f82de0342166c72112390b2646185ed12350b1e463880f122d071617a8a5282e305c427684f302e6071400b42bf85ee001413742b393ce07cc00b42ad8df639b20d2c2cf028a069424642a9877600cc1b642a78dde0a4a14ec39d0fee370413f4003800626aa14cc0030fb5098e00182628527000c3e7428d8006289a144c003142109fe00184c884fb000c26542778006133a12cc003098d095600184d08493000c4eb42438006258a120c003132108ee001885e8473000c4d4422f800624ba10cc0031451085629b83c683f71c243a241eb8c0e450207ac09701ea443a0f3cf1103e208ca0e1c50d0e6a14e20dcc1a10626366c0f58efc835b0b8478941ab956241846cd419980060644498418b86b6405c38f84848303059c386416f82de252c33f894e82df1a042aa413d867a1f046c3906c822f045c6738d0f0dce35da08bc6790dbe339c3768d10822303a45e040f9996232ac1ce8003196232ac5fe87f708ea379a06fc973121d03463f38968811b0b5c85b407f800624c2020c38500f1003e2908a6c8007037c0b7800f066201fc020800303d229f4046831320463c9c7888233209617ec7044003822e04f4182850100fe010400781e9011a000c06f8331022203e428c886711ea034449b413d80fe010400792371209045e03f8041001e07a4046800301be0cc408880f90a3248dc189852b127a241447a899b022e22640d5852d10121d8419f82a5055606844a2893b1b0a083c34f90971341044618981ad1ff604f415b8f070432426206fc07f011a010400792370ea101fe474808d0302037c0cc80f9097212cc28c800f00fe07a400188671222249449e85010612070c4cd81b91bee14b419a832b061e17943ff818b042a37446c387e921a20324311811083870d6c50d85cb088e020c7878ba1077d06e649e83090a0203e428c852b0e92266c2968801108209fc38d419981f212e40c080df232203e428c800f122224f41fb8309033214b4400880910821d8438d867923da2414567901111e9037e06f8311001e0cac7828181968203e206fc08d01be23d44338905063a003c03f80f90a3212ec259893b124a136488e89370356372a06fc07f01f20c5c25d84b3097224ec4928911058a1a743e986110bfe1b1c77d80de81f301fc0468516801f23740c0818b011a01fc28b8519030203e40078501120a079c2178f36833302340cc892d0a32247462d8936801f070c0c080f900fe02340dc800f127a145c88e8b40801f0c7c28b8519000636dc4338dcb001e2864922893c8387060407c808d035601fc28b851903720c7c25d81c303ce3cdc6e58439142e28549358a1283cf023443341c38a3206ac0468867176e3cda0dccdcf030106ae27f891c8303023445b88dd10ce06044478a3e8303237403f81ab03023a048da851d10ce2414536830111d106ae4928c8f00fd060645b88dd030224da007ca1f191e) (ReplayFast.packedGroup 6 0x3d241fd8001044208940038005007e29640e385750b3e0a2c026809d09ce025c04f81af04124a0204fc23f04ba3efa04ec3fb07d2001427c84690c26389412e816880c30e0c20b90c6800301147a48007038e001401f8a591c0a167c0e585751be6027c06d81fb07d207f471580010a4e3c2c27c9229035d0006002803f14b238140fe80451e9207ec1f485750396071c003809f01b637cc2cf80dd01c2027400081a11c5e0824309860d00c211a433b84f90c42105c3a48ae68003001401f8a591c0a3d241f48e2b1be6001c1d58385038e167c14581cb1c4a092c19482030002167c7f0839d2512428c20b87468003167c7348000840727a418d4001800201e60c8822e800337cc13c830d082e14e43a283e10db60abc3db876b000201e20fec59f1d3d07ee0028575007e072c52c8e05000e01147a4809f01b60eac2cf8e9f1be6167c0348f5902ff222c831840709560f2c54140db9be60eac2cf80690a160fec289823b1d3e3c7c36582910d92153c06d86330bbe1994169874681b7096c72b409f9be6167c0348580809b126c2508a6a808b011423e80db000a00fc003804d0242025e52c8069002e209c04f823b082e13e2026c069000a00fc52c80db008a11f424181c7039639642cf80690706027c27c8e2b082e1c2408b8218808b071c2cf828b02d2001401f8a590b3e036c034817f008a025c0264045838e00fc702859f00d201146f9882702720e0a06dc03f1c0a001c0e3859f00d21424240823b01b6209c1c1813923a9036e0e3859f1c0a12040038509047637cc022d1d5028a3a7a003c005007e38141d581c70aea167c14580e3000e2d8c02280db06dd060e104828e81b729642cf8069012e036c0b48dff013e388c087c41700fd036e0ab817f009a034e284807e809b12247a5804c812f118c74f404d8ede11ea022c0050aea00fc52c859f051638141d5800716c6038c03480451c4a01fc41c8417009a13e41c183cb079a1dbc2a7801701b6060c0bf89eb04420972026c005007e38141d585750b3e0a2c003807f1072105c5b184ef009a431c74f404d808a389401f859f051638141d5800716c6071c0348017009a060c0bf80d3070637cc24c8f2c809b00fc52c859f051638141d5800716c601a400b809d008a38940e380e3009a097411280dc80f32c7c590863f164901365b1816909363a7a022c005007e2964702835b0aea167c14583ab038e001c5b181cb0342013400a809d013e04b402284df09ce222c30686010c26082430a91470cda19d417f919b00fe07ec098404587562d8c071859f00d2011403c84a102d101e653584f91be2142c1879183032901362cf828b07562d8c0718069068e0362022c3ab1d3e2d8a003c0e3007e29642cf80690aea00140038097002e0114710804d1cfa1d541c1404d88d611b403181fc808b038c6e6400781c6001401f8a591c0a0eac1c281c70aea167c14580690396044400384190dde0b54026804500f20dba026c2d5000e038c002803f14b238140e3859f051601341ad807982d20c7404d8e22809b001401f8a591c0a0eac5e38007187201342cf828b163e0b540e381110396106437783851e9239f403c85af102a205c3e8876b04ee3a8424784951806043c66f4079807e3d241fe8e050756167c145800700f2072c20c81c70c72106c93782031e5201fc0e580e314b2001405c809902d206340c9826904da09748e08227057239c46f94203807e072c0028e05075615d42cf828b000e01e420c841b0c72080a16ac1c7007e2964002859f051638141d5811103961064377800700f20e1403484dd09d20b547a48383091e38ac13b87e3102e011466c8cdf0af6392a022c04501d2105220dce070c7e1904675441997922c840748cd6882f167c034903c8803197c11783830a4a431a101cf49038e01a40d79247040e080c0b48357044e18ca16ac005007e29642cf828b038e01a40b48dff08fa120404d84f907060476292807e80f329ec7f1901c800f071c01f85750b3e0a2c70283ab02220e1403481cb000e2c7c59086ef008a0dbc23882550fc6205c2d786390c7e19045928b230bae082c30d404587fe10045914007838e00fc52c80050b3e0a2c70283ab02220e140e5800719ae2f1c377804502ae300c75087690ed61f4440b82d504ee16bc2388477091e3d2480e8cdd07fa0fac7038e651d61001e0e3803f0aea167c1458e05075604441c28069039603a45e481570dde2e8c00e841506de11c412a87f30ff21f8c3ba876d102e01e42d780070c8204747d18bca882b0ffc5e584018c8216bc40a87d11e7a09da088ccaf02222c62073cb8301ce2bd45b243f788c63a3c27c40cb819600bc43443f582a63f3a063c0c713590f9e34a9008878f251c1e3891087cb10d448843e1996232bc31f8cb287bf00145d28f45078b0f8c5da437386e624421cec6051fc22b148a6434f82923f821a3c18d00fd039e07480e715d90d1618a873920dd0c261e28308867319a40134325869e2442185c09f0e550b4e1a2834705fd09162928463105630fc21941418a4a1ce470a413b827635e43718d7e82771ba436f8d7a8263137c4ff40f78a4a1ea2061c2d70b9a01fc0a0873321f61c34385869b048a112c1b380c30d12057413040c38e6604ec03f870b0e1a1a6c0a090fb048a112c1b3852f1f0e)) (q (ReplayFast.packedGroup 6 0xa5e1b8806d069a0f0c14b86db0de631ec18ec4731cbe370412a429786e201b41a683c30b1e0f0403f844f0042012c5468a8b0b923adc0208c7b0eca1da43358c070fa2153c14b87d9047e09a4634858308e231e426a86b30bae177c2868315015a39c47074297891e124c36a8c2905820a5c895430f8eda010216ac5d705a90c3672e8283106d0c1e70281da8607196463f42fb835a08b463a80d918dd0bde1f2812485e71d1c8a9428b9896124c1834045851601120e6c1cd039e0c220fac1f51906101a175c89110da17c444e42db8e1a1c2c16d866285bf19dc18d418b9a8a06dc69440a98ace3b52041c35b0e22062c05484850796020c50642db8cd62a4216ac5951c810b4e0198304857f137c78f8f7315bd0ae65c6849316e10abe5c8849516dd0aa615481c7036e34b2154cd23016a3522148c509074d0a3e05a8d34843b08740e38ad681af149406b8f8e8517124c2488c66850f32f40db8cca850b07ec65c427f9aba06dc6a0427789263b7471a8c7084d70e142d54269870a09fa12ec38504ed09661c2835284af0e1412c4255870a095211fc38506e908be1c285ae845b0e7c488407180e22442113c42b1221089621489108447107c48842218986244210cc441122108261a88910840f0e944884203897a24420fec395122107ee1c9891083df0e4448841c7871e24420dcc38d122106de1c48910835f0e1c48841ad875224420cbc3a3122106262d28910800f0c0c00341838afe08b20bbc2fb05ed055616581b8805f032401741398a220f9a027c04f065d048e1a2807e82270ba415f40fd8ace0aa2070c32d2381036e76391e1078d03662b38a9a81af1424292922308c647bc2cd848706fe002c14c40c192220bac23f82de816b0e6448840b39c86118c06b40ad9bc640e439440ab88c609ec72181390151027e360925080c3124c2488c42808b356462c84ad092a24b201fcc37092a334a00ac50b04263eec203400798ae12546a9400587860c242228a5e800300fc2ba80690b3e381414583ab000200546f98007020a00141b7804501aa3e9a022c0151be638942ba803f000a0dbc2cf800700d216040bb4005800a00fc52c8e05075600042cf828b000e041403481cb016a02cc1ff83fd1c4a0114030846b0705018673e8e6522fd001e2cf8575007e072c52c80051c0a0eac003809f015601a4000823b1072105c00a8df301460dbc03085d90a9e0e0c1e886770d96028434c8201030606ba030c06109f102ae32f809d10c1028e41c83830146153c1e590c7002e07cc091825a814719dc3658bf904020f344d9409f8b3e027c00a8636813f027c003823b082e15d401f8839000a296470283ab0a7200546f98001038e167c1458069039606c41e585d70bbe3f7c1c1846b216638ac24d92471c4a0ca40b4863300761ce44ec811710e222744fd80cb0f4a21b204fc0070476105c2ba803f1072296400a859f00d20dbc31b8fdf00c3118c1c140158002001c002803f1c0a0eac2ba859f051606dc00a8061013e175c051823b1072105c29c86491459028e2ba803f06de06240828a7b041605dc094861f140602b204fc575007e001470283ab000e000400a806106de071c2cf828b013e041453d820b1342028c1d5859f051604140c4836f036e02b47f140a38756041452c83ed018229e417080a31c4611ec13940a389423f8a04fc005007e38141d5800700020054030809f041602fa04fc0070aea00fc0028e050756000400a806106de06dc0e3859f051601a40d8809f03de028c2ec83830a9e02ac07e918e815707bc7ba803f0aea08ec1b780ab02ae036491140ab81c205a204fc0070476105c2ba803f1072001452c8e050756000400a806106de01a400b8467012f3f2c27c40618b3e0a2c03483ff07d20fec08289d10476018400b4015813e18e40028575007e072c70281c7000e000404b82270446167c1458015035e02ac41c8417022605a406d8f49027e0f2c31640db8b3e0a2c0b4822700d237fc23e80db0735044e2ba803f0396381400381b7012e088c1138015035e02ac0c9819103620386097885110aa0a1442940ab8002001c002803f1c0a0eac0e3859f051601a411d810501563e9c1c1820706ae0b6a00ac0050aea00fc52c859f0516071c7028007013e18e40e58001036e025c11382231e5209740b48199044e01a411d801517420e6c3d14015831a01a405c80db002a126c0aa409f813e00142ba803f0396296470281c7000e025c11382230b3e0a2c03480e104ba05a403f80db09360e0a070c227044606dc0008007000a00fc52c80690aea06bc10382ff0226036c11d822f1f4e44945fa40db94b220e420b81911cfa3b5c27c409f800a15d401f81cb14b238140e38007000206dc04b822704460eac2cf828b00d206c40cb81050476218441c841703262fd41c1846909f2036c0ab809f0eb20dbc0d691c30cf2214444282571101036e23481690956097406cc6b910a2214c1438884813f00fc702835b0aea072c0038001012e089c11183ab0b3e0a2c0348105152608ec430801714ca2fd44ec8759224a44b41358620812f0eac32f809d05e608ba022c09d07d61002000c007007e38141d581cb000208a4022865f013a08bc430882700d2001c0c88096813b381c20d833a812f005411d818d01b101162cf8e9f008a) (ReplayFast.packedGroup 6 0x92c37f8cdc806b00145bd802112e62f1a012c22d040e1b6c0028cc719c232547368ecf1e6a3d4432a8b81179e008600d87670eca2ecc31a8e13009e33aa002c025161a001436d8021035a081c0fe822d18ea31cc6388c6f0b220c0c35b4021804200140128b0d008e01240258c2918d231c401a8c6d039e31d4371815a806b0094586804918d2012c638859f008e30a400286db0dda1b9c63d853d18f9008603f80050042014401a8041244624b201ac03518ea00140108c7d0dbe31ec2b286e718da018c63883ad18de01040b28c29000a31f436f8c7b18fe014436d8a8b17ee042c29a85310fe624b43ba82011d322fe42574041800a008463e86e706ad00860128b0d039a00d463a858f000a014436d8025161a2a3454583ad18de008475b804118f61da42b2866b0fa2153c134847108ea135403f86b317ee143418a82671d16440c71581db0bc239c201ac0050dde31b404a8051006a0eac637829d065100d600286e918f61b8c63e86ef18da025410b8c290b3619ac2d180510db6009458683c719e22fdc00e810900821d943bd813304f2440a002c02500ce07940338c6d004a2c3402f8c29008e001463e8edd04c60a0463880fb04ba0eb41d887f10ff231bc63986350ef61db4010807d1ec204cc03a8c6917ee041c07580e900d22dcc5d780351b5d03ee0128b0d000a31f41318c7100ce0c1a04ac025039a2c32002c067004a2c340ed80fb17ee001404a82fa800b0094586805f1852011c0028c71075a31bc010831d008231ec3b487d106e903ee012806700be423a04ac025161a2a34545820703fa08b46398c7118de0fbc1f18e2b1755019e0128b0d00be30a4023806318e205945fb801d0212019c0d68207045a31d46398c6f1d9e3cd45b98baf012a03943a9406780be30a40b28bf7004a2c3400e806318e2011c07d83ad18de11d4033825481f70094586816517ee00740318c7100be30a40238c75052631bc1d58c7301f63b7402087690ed61f4440b8255045e11dc320834118f60b5463b40fb804a2c340b28bf7003a017c614804704ba019e18787f880bf009458681cd004a2c340c18c6f00ce08b407d8c75076231cc1148b731fa6123c12e87f90eda3fe4074805e845308b40758ff90ed21f4412e848f1fa5060e07d8c75004a2c340c18025161a03ec63a83ad039b0014638418383fa3ce4638415b8eb231f207dc0250b46057c0f24063804a0014586402582b600941d78c71077631d42be8063030630a40b38c6d0dde09743f88c0701f5060e0ad8025075e31c41dd8c750afa018c0298c731dee1f743e8826b04b900960ad802503060ed41358c74830731c40ad8053077e060c0ad805318e231bc0318c7302ba30a477b87dd0fa2073207dc06300a631cc0ad823f0822103c02a8baf18f231a411480fa839b0cec085c47504d10096637806302b600945b9810b18e2073412b82970fb9095e0298c731dee30a4208805f80be2eba0e6c15b00a631bc08583bf18e2060e2c581d118d1042e0ad83b518ea058c0b38bf7054e31b2012cc6f02b6018c012805318e60f5408584750675042e12b8dc104b1018e0e68053091e16c4639815b1e0631c41da83af00c631d46378c7906821bbc15385790aae2fdc5b9810b1852406476e405382b60ef41d983b918ea31c4637816718da0a9c5fb818302b60ef463a816718da1bbc1dc8c6f076631c42be82a717ee0564614825d00a60cba14bc7d104b9060e24981591851056e0c18c7103f631d40e38c730606060c638815b038e2b34639415b830631c40fd8c75036e31bc73180fd038e31cc1f18a8d151609dc0ad892c84ef14945da415b82b63c020c1cec904ee31cc7628c790b22166c2cf8c7518fa31a40f3815d0dc631bc6148e3f18ee154c31d8183039909de05a819718de294463a415b891e09da028c15b00a109ae37781cd82ce31b20adc203091e09ac0ad8c29092631c41da81cd161909ae63e8edd0dce0d5c61441cd839a059463686ed1d1631ea028c20318ea1b8c63e815b1852124c638859b18ea123c14b86e918fe1bbc63d8ee518da1be47598c7904f20adc63485790816014463b81b50aa618ec31a881104d50a5e0ad8c29092631c463a8297075e31bc149833b82c62fda14bcc29092631c42478df503bd056e0ae815b161907360ad8c29008e001463883ad18de1644036816905823adc7168c7a82b70014638815b0d11001600281fc82b700143ac8c70800b0734002816518d900160028c7b039a0e0c61484930dda09743f88c0706a60d32002c15b18de07341c18c2900fe0a5c025837100da2a3454585710cd6001474e8483076e163c3798c6d03221354359818d18e61f7c19d831518d23fe488184a301d22eba0e6c07f06a207321c1c35302ae07360258bf7003a01043b487d1039a0e0c63d847704aa1bb41ab41cd97ee00741b8806d185205a47fb81cd18d10e0e14b806d06e20c24025833a86af057c636433b8eca301c6398c7f06ae0cea1bac25d06af123c745435380fe0d4629b8c7e869b012c1b8806d18e60c240ab8c29092624b403f833b068b04c456f433b847e160c2c5841118f231a45d7864d1d990cbe777823e865305945fb429798fa098c24886e718da0dc4850892c82b70dc414b8c7d092239cc13187dd0dce1f44636892d04d212b423a815b17ed)))) (q (q (q (ReplayFast.packedGroup 6 0x42ca082cbc7016a2f0a07fc07f0a120514299850b056e0c44031807f028a0afa07cc0f9181a331c1538ce881f71b2478f4043861214dc02181fd168e06b46aa40cd850e079c14240b7889e01fa054cb2901d2337a04ac47b230101f628482bb23dd01d6095849509223152039c24f183d01a657881ad1725019e5c681fb1725017e59f81b7168d01565ab81e7167d012e0258be9038e2f8a025c19703f62f82023c04717b2079c5f14047836e07ec5ee404396ae07ec5a3404180821b9c36f8bd480832fcc3768bd6807b2d9c0f38b68804b07ec10f40219712079c5c9401f88ee1bb43af401b8a12118c7c7830b09f1004e01e91e1091e00f402580410b220094002837f1e72002c02191a100362c6c583802b00262bfc23a8109023609f2009c01b0b220dfc00591a1163615840158e0516263ce45838b2300263cd400f80471652008459382670259011e5898af30df636c43278b250462086c11c89a708960c944d1401f803616441bf800b23422c6c79c8565164e11cc023801e804311cc14185890cd23be44188ddf105220342f38358803f2c8c58d81a315d60f640fc898913161ad483483da803716441bf800b2342381479c848f1e6a08b465f8c351786007c010856519861eb45ff804716ee384c3c5801a808f16441bf801305963a32010c6fb19122f0c6d8864f04623304010821b16ee08e4225845314e5007e00f8cbf186a3224662855b0506162472e87950f2e2ecc3dd819f1df21afc1258cc30cce159438086b2808700f42c8837f0086381479c804b1e6a0104012846300aa08b402f91571e3e488c0238ecf186a2f0c6448cc5090a0a0c3808068808f488c78f8471091e084c023806704821c040b28d8c80cf001400f81f9217e32446768c3d01ca01cc6208e5c808f2dd45bf804716d9017e012803d0082012c02a859106fe002c00880050df63bcc03385671d9e0bf41568adb0426196470a805f038a0902033c22d003e11c42478cbf154e2a942ad806704fa1fcc5d98e13033a293c5bb40558b220dfc00580131c0a3ce479a8a35146e2c8c02a86fb1de6017c03380752166061c1d091030da202dc1a18b0b02720bcc11c40759e6a2bcc51b8a350b220dfc0088e0500ea38ac284851104860a2422b828d019a17c411c845501fe090203acb1315e61d6c1e88b250462151410d80cb1b62114c11c40678df6118c8fa8bb50aca19ac1e590951b61017e1e282fc80ab2c4c5838af322ae2ca4911828300aa01a2025c03d00c6017c1038067009501a61218249019a0a8c11c40678b221c0c0548b25082625cc579405f807a47840028041007a009402f8ac70426012c381899880bf123c55680630ace2b6c01c8f5518620db41b58c8d08e20fac79c8e2b1872337c023c27d1cba1e6c3fc4041807a16442f2856300522b6c02f80410ba6194c8f080631cfe011a031c063040e02d458d4063963e08b465d4041807a017c2c886fb0e06018c58f8b29016a2c6c0208e7f0ac62b6c2f280290b22019a031c56315b617940148591040e08b466f8cbb1cfe018c033c067008f01a44b9804680d320ac098852514d6462a033c97116c6041442e4063891e12541c08c3880bf158c2c886551ebd0106247849507022c1a01ec02500a200f40fe81b71636010432a912107e2017c2d08b290922066422f88131251017e0fe8054808300f40fe8051036e2c6c7678025000a2c8c109804100ab1c0c595404183fa06dc58d8ecf15d607e42b38f51164a160c02089930ba6164c5898e1300aa1e2431a8625036501061208ecf00822baa01ec051004a2c741168cb90ace3b3c5bc803d0df616846d8821315ae0904020c44b08a6033a01ec22d1972159c012800519a6010432a912108f211c401e8c0119aa1c0c2e9854900ce0ce46684041845a32e4767821315ae335438185370481009600286db004a07640e7805100be018c0fe822d19a601046458cb90aca16247678f5119aa2de466786591e7615240338ccd15ae156c70985d514661e2435d880a80c7014411086db16262c7459485870dbe2c6c5958b270ace3b3c7a886591e762bac592854900c62c8c033c3f11cf5018e2c580550ab6384c2ea87890c6a482435d81b480bf014436d80050b1e168402f8b13163a2c8c02a858b036e156c58d8ecf1ea22bac5928e130baa1e2431a9209036a199c504405f8db6163c0fe822d19721adc32c8cd480a3014458f81fd199101460e382071639012e595820719c1011e5b181050475010666886df19a500962c886db000a07640e780251626010458d80b50056158458f8f3515e6011c2e985450ac615945918b270092267c59240498b0a013c2ea87950f3615046f6404783b2196459540418db6010458f8f2b15e6104c59280a9165501067368ecf1e6a3d4432a8aeb15e62c945918e13006b1f2c0274025839e1b6c103822d004a00d46448c8d0cb239b201ac1cf004a08b410380351976164432c8f3b19861b7c66286db0ba6158c65f85471e6a2a940e7822100822f0c36d82cb0582369466082310b0a013c10d85d50f3615044ce40418b2219642e985471e7609348fe82d105821b547158b0b0e9900d6002801f0b221b6c7368567015218e432c865319b633642c285d50ab600d401c836b07a63cac5e3804f0f2a1e4c5d9880d0be6067c33387170cf6) (ReplayFast.packedGroup 6 0x51405681ef00fe149441580f7068a14e43668f730322142c07f837f020e002c8b88305078d02b60868145015a04e68fc807e821b496c0a280ad095a043418481a50ca6018412680250cee095c0b2909500fe149456f853509de178c1728139027e0c640314257828a043408c4255840e071c05a8b34837b1ce403f410d828a02b425680250cee496c0b3808b010e020403f91f915be08540b1846b002e04340d281bd044b08940e2424f844e21e20decd07048206f467f8c17048711dc3af41bd836e07ec6938c5d183a3d143d68c72821b1ce40de810d1a0e0344120cd4903f6358a086c197038e02d40868d510dda03420dec0610ca6096c84a410d9a0203f467b40ad828a02b40b3895e815b0514702810d1c0a02b47f2411b8f220dac08d8e22815b1264366837f093e381492d81a5015a01fa0d2c0131b6102b629a824d004a194c056800b2342018a0bfc207016a2cf2056c14509122c2c0b280d90ace486c73e817e804b0514056824d00fe149429b8025244606f47c786cb0d9a3dcc1bf800b03123cec39c8a7483130f1c14c818183022b740d68a408303081c0cb8a42804b051401284ad1c0a0436160829e804b02b4120872300fe1ce429b86cd1e7600947b9837f078e002c17a4025815a01fc12087390d9a3cec36587230e3e14dc0cc818d24b6051456f830909de058c10b81a5232a3d1c359862d0ae6009405f923f009644bc08640258426093c01280cf030221840c48858848302b403f85370326496c0a2862122ee08f415b874504823b242568deb0f9a13542a28242849f02fc11080cf004b009401081c7171d092642c88cd05d617c41108896848738dc70d4241a4b6188415b80ad00fe14dc0a281690a060f1c12184d50959085e01982f4815b01fc92d81450a4a09040568509032220ac7218f8f0d961b34702837f001609140b4812914ee085c4e090e503c1085e6f1821706361162122c4630a4a05147218509056e2a540b28245052102b6160824124b605140b48503015a0984702829f0d9a0dfc8b8826d03c102b60568243095a16841a242438aca38146cb8591053e45c42e986cb04861352056c525015a38146cb829f22e2379426a40ad8aca12b425486cb09aa137c05642418a4a496c0a282bf0a72059c4af84ad23f21b2c12082491f0616840564249848205140b3895f095a1b3436591f9057e496c124831b015a15c40664249848205140b3895f095a1b3436591f90322149415f853924b611641218fd7042e3d1c1718248848305140b3895f095a1b348fc925b1bd6135431085450ad608f412082499c6e4952121c315042d09060a282b712be12b436580ff0322277c292853924b61164120831b1bc909060a28525095213cc27784ad0d960adc0b18113012a012210ac2b702c629bc13a82e1039221220d2c2b7047a06f44ef8525028a0be45378efd218614dc0d281c921320a7c70c82ed0d9641243e6854f020218cc4af90790bc506f629282b7028a04a47c7895f05f104e636686cb0d920adc11e814502720ad417782f1037a085409480d6842b085c82483dd02c614dc03141bd856e173c80741398d961b3410b86c9056e08f40a28139016e44242e78091025208541848001230209c209ccf17047a3a9c0de801702e60a5436586cd042e149436482b7049a03fc738813903e6118c24c909520920f740b18260842f1ce410b423f86421e8211dcd2503ce355402f81d9002634146d886e704fd08e610988cc845f44ac00981dc80472214011888084531cf42e6844b043f3ff416d421b9c0a0192061cf870186033a10bc50d0f0907be0c9807e837f0c9469f41b99fc206fc01841b186de0f1a030c0131da900fe030803e8317062c05a81c71a41038e10c8425122d01e60db8c8480e3038c67c4035837234b2009c0790ace172401a801303a238140da4013806a004c2e185c90b8e150c0388ec90aed040e64c8d2b009e2f6a071c22d165d01c603c85670b92014e65d81b7199100d601a80710b92150c7648052806b00d407185370475038e081807180fe17240388e050ace14dc02f40718026170c2e485c70a8615da01ac5670b9200d40f7807101c6381402f40e3962e08b464e40718b9207bc01a85670a8607447648c9d036e327a01ac5c30b92038c22e85370a86172401a897300a7159c024ccd5036e331a01ac5c70b92170c60280130ace012401a8afd045a2f7a01ac5690ace15940d8807100a615a42b3822d19fa320469e80351e6506c65998b5f16c22cfc588804f0056282a029c22d1a7d012660285630aca15a42b3855100a606c41188bcf19de331c67a915319e600ac02489ac80bf017c0fe822d1a4907e66b2876f081107be2e185c901c60c8a0e7c589061906d60da8b3703fa3472009c1d90ad2172400941cd9c563e020dcc22d169d06d658f81b9199101e62e181b50b9201e40e2c22710c101e62e181b500f106be31e81ae836b172411241af998206bc66741b39536388c0d1c543033b046c008837e8313062417b41958a6e0f1a0adc32102b5061e39a90f882b72ee40ad41838696239a0add055030904e61e484f88267357c0fd8d448257342c59881ef1a05046e2a2836307a1042e16388cd0bde0b22083c10b09be14240838194821711fc084c1091a62081c59f4109816a08b45a94107a42a)) (q (ReplayFast.packedGroup 6 0x47400f8ec900c9011e04b800502ba04040018347033204747e880471c86080407b84ad0146194c085859f22ee017c068905308060a1402b883d0196041202fc05f032e0a3a023c0971fa200140ae810100061b142cd858f0b3a0a3409c819109de45dc15486ed01a20d1c0cc905308060a1402b883d0196011a04bc00502ba00cc03880911f4101c609c8fb904d50016001811d000a025c0508309030203940698463049a29ac0388db481cb462c7d08319049a0132050c11d0ca6099c1228950812f173c002800300fb0c24000c00103c501c608e800d0632126c04b406980e202d41038b2c805318844d88034800b0f1c32985cf0211000e00180050b9e059c0af80050142000c08e83c7061215b41bc8ac50052053c7f8834e80530b2c0b383c70ada001416b815f0142000c0808165068e066408e80291f5e11a4255807d203a03ac1b74029878e15b40808be502da095c1b79167017e0312002c00302be05940b3811d003e00141e3802904d2098c8c5402983020c241e38101023a00a4069826b08c6095c1338077022a166c34c904708f500a61e38181061204747a2918b192e0fa41ce859f03bd00160018167023a194c3238267048a0cd408440038332219c001819302be059c1a381990bca047416b81d50e2217f40ff8005005203c40508a0f00ca11a41bc84f90ede0fb45b1400582ca04740018193041a075438f82570e4a1854388815f02ce0d1c0cc83c706120fa41ff82cb1c4a052417a81811c56459c0e28b5100d200140728b0118e62d3c36f8834838b08640e2414986120f1c388811d01420d741bc831b1fe205220ffc165023a000c0c9820d03aa1c7c12b861505ae057c0b3801f014200920eac1ef05ae047400181930e8a0832002cbe9035a2bda001c15f02ca0a941a381ef0332047400181c304c60b141678867120a0cfc3e188411eae0cfc3e08d8702f1000e0b28167068e06640018005023a0cb410687250e3e095c2b6836f0ab203ae8b380c596c6219a050c15321b500160b3815f00060474196820d0e4a059438f825703fe1c440cc85e5078e0fd42b182cb03aa00a400284f90bb20fb41e8861b0142083a002c11d065a083438f8469137202fc43380eb000a245c471851f084a0312002c0050862300c3d68c3881d72df466e80eb164d07fe196831f078e03c60aa81a501e1000e165816705460f1c2b686170bb63b0430e8165068e06647b4825706de459c00182332149000e0b382a3078e05947b482571e920c2400181fe854715bc0af81ef0ac6185c160854d0e8a1b4407b429f817e02646c2429d823a11ea0c8c29d038e064214eccf9036e33fa029c053038e02d465c42998532065c0fd8d468533353c0e38d608217166c8bb811680ff042c03f40fb81f601fa114c22900fd030e061807e852f379403f4187830e01fa14ac2d300fd0a461a2807e851b2b7c03f4289852201fa143cee700fd09de13b807e80fb01f403f40d781ae01fa00ac01500fd05060a0807e850b37a403f428192b601fa098c13100fd09fe182807e8203040403f4271866201fa07bc0f700fd070e0e1807e84db26fc03f426ba44601fa09bc13700fd09a6615807e84cf20ac03f42638dea01fa130c81300fd0976532807e84b72c2c03f42599d1201fa12bd1ef00fd091670a807e84873e1c03f422f8e8201fa10ac44b00fd083629c807e841714dc03f41ed8a6a01fa0e0c53300fd0656298807e8327142c03f4191816a33da02ac07f0a6e01520c7c1ad03ce2c6a0c6c07f0a4a20ac37b80b281bf164406f41838a860db207fc5cd08b1038e07180ff10b105fe1e182608087010c03f401b80fe149400d41558026174a09fc6e704c5046e0058ed88217143439c853881f711ac56f40ef8b9e007a000c00103c9028e39e807e8007007c0a2800300fe063429280ef03261d148e886c906ee0de43198acb095644242e8809109e213cc0ca81910632297c2b880dd014503be15e82c50e89000e077818f0322000a077c01f00fe149456480ef0c3a042c67740ef8582007c0a2807f027e0d1408d8e95105603dc26a86330a4a14e407d86cd0d96139427184e101dd04fe00f807f028a18cc08d83bd0762054c74891f915be12b427784f109e611a426a82c101df172450780ef1f3a18cc03f818d01ba04fc0aa908710ee1ed46be413f841a082c738822e82373ad4319807f031a0b0408d813f1ae9046e06e811b03d904fe06e8d1517e21bbc065411b8c6624dc08ccb0511b90436663822d165503fe1f280ad81c6218202fcd6303ce34b201ac17f0069009672382de803f01fc00f85370159007e0cc801f00fe02b4012925b028a488c8fc832b16161b34702824506fe486c008805f07c6093413b405f961647bc1958525049a046a00fc0ad004a19dc92d814500fe149402f8167042a058c4af84ad0d9a03fc70a81a5020e007c37481fb1a0a090c60d401f9a26007c61241079ab607ec6bc40ff88b20b4c07f80bb017b356c0db8d3e817703440c1868111d1017e0a280bd058202ec021805f0632468205dce0501760dfa05ec0ad031a009492d81450016041c0b29171038214cc05e805500863eec70289ba817b093406e91a100be381414f921b1376069471581a10c9e02f48a9908710e5041e0a2811881ff3f5c775405580aa06b41168d36815b) (ReplayFast.packedGroup 6 0x1f5c8d0401d8046006c00f8003003a2ac475d81e91be500760cc80230036007456d8003023a00bc0d3803b017e02e47c4816c8077000c00d85910046066401782cb00d205540808005080a3ce44b9816916c600ec42c8249006a1bb40678223172900be165830680473a5400d401d803a059c0b190d6803b159c031401b823a006c011801d0a86435c0af8064803b008c00d8f17000a000c08e8041003a163c8e39103034a019407082cb005d00760018041023a129c098874501c21c8c23484f309e2137c256814302ba057c0978e8f068e0664011801b1e2e001424780a700ba01342de8a0f03e2178c00e81db1e1a016c466805f10d5016e088805b163a33240748bc480b7016c58f813f19bd016e02d843113ed016e0cd8bb9030a1f046c390150862259a00ec24b0396097c17f822b00e201ec00e805b086210344b2815b13e90076208801c80f72c7c6578c8d00f6337a038ccad163a322c03d8cd2803b2e8c5e28bcd15e60074605405d866642ec0ed825f05fe0acc50781f50181016e0e5825f05fe08ac08886e701522ea45df8afb24c62f9a026c15500c20d542c982311e8a07e40c581b5035e02b2017c091028600bc1e040418202008c00d8f17000a0474020804d0b1e471c032815f02ba050c0178326809b04040118005023a12b4253815f02ba11a435682751e8a0c9a020c1011e2e000c08e85b500ca2b140af815d02860f0401784a71d1e13cc0988469012a19342a782c30bc500be08e849d09aa09d47a4816d1779008e00d811d02ae12b42c7806480373c5c001811d003e051415b89df051a0a4425684df09de13c4279801b02c60f042b38c0901de1d1407087230eae08d40ed811f03e639c200dc2b7028a4422002c0050202006c017802304ae010408e8591075a007c88180b28047006c0028101005e159c133864d068e118c08e819902c6055c09481271c8604e42cd8f23075a2b6c00f897301be008c5b18e7d0cde089c533402390a216640268023113d013604287c0805f047402b825b02ae04a427a8e428037006c02b8163078d006e00d846301ca0014080804d005e0574038404d823a057c721859b22060adc70e402f88c60004072402581a60a240c0800d072d006e12b846301ca058c0b2800104b5001623180d3023a0014012816302ae049c72181390b36006c126805b0302062471583c7033a09c200dc02502ae04e408e8e430b36049c090812902c60594002826701a6066400183791bfe05cc01783c714be0d7c562801b1c561d141e7809b0e2e09b42a7862d05620c5c333804d01ce017448b851f173a28aa02ec13d2276341c63980cf0d162e5a026c86110b2108c6838862805f05cc2cd80d31e46096c27a87111f5a26f2012c00508c6095c143802506c200bc791804184c204e42c78145220500be2318287004a0d8412b8571023a03941bb8379158a00bc14d8ff108f60f3c00b814b220500be12b8463050e15c401280e506ee2b141b0811d04d61e8c0b9847b079e26f43a28266804b118c1438257000a0474126805b052a0a240728181001a002c25b847a800b118c08e800521aa095c143824d00b60d9405580e50b363b240c4400584ce118c069811d02c6055c09481211c8600140a6835b010613d41e3400582ae04e408e8e430b36049c0b1816504ce118c001801f049a016c0c481811c0a25cc1e3827706c60f2c2a78da90e8a09b417082e5056208dc92e4003823a0014050810b029e000c231814d23ea095c126805b14d6058c0c040038332219c02e802f0216075430a811d0326083404b80a1000a0d1c0f7800302a600940bc8d870f8224145dc81848007025c29180c900ba00bc08581d50c2a053c0508003068e07bc0cc812f0286051408280f70082013207bc15d00ba042c0ea860f093a1d6407b41058bfa1c440c9811d0ede459c0b884f908d2283a02ec02f0216075430a814f012e02840028003068e07bc0cc801f01e2069479c812f02ba017408280c9044a01040da91671f410416466805f8a4608fc442405d8a4601360ad8900805f04740858193041a07543928615029e02840028003068e06640a4801f009a057410b805f005e019407284ad032213bc36b859d0dda0a1414c91c90eba08c4063402f8292053c08e810b032608340ea8725009a085c04b80a100060d1c0cc805d1d923dcc0e28117050a1d741c5802f020901360a481d50e22042c0018309078e06047d0804d063105260ea87110216024418483c702920de41ae8ff10099075608581ef023a064c10680a1000a1d120e2c10b023a13bc1f48e8f02d616441e3416d832605cc6d0414f823a042c0c9820d014200140f7871f0e89042e0f7810b120904f609e88590862245a09ec42508462182085c0970bca011c085813d20da1e044208507127904f619083f90279042608487c082172474050893b023a0cb4106871f008e001400185e5021624dc21d8e110c89042e023809706422084084cd87202903de0c9811d094e0f0444d83e907fe0d7456284f902e22552075c11d1ee605aa072c28d02ba0c2202dc11d02aa069402d40a1814204740e1893c8143025c02381ef143a241204bc347116d011e0cc8866800b00140ae80470ca63a541484047800a000c04b8091008d025e051870d0ad6087a02bc463050d011e023800502ba))) (q (q (ReplayFast.packedGroup 6 0xbc7028ced162a0174247811d09f2126c7148b0880c715c472d836b001a002c90e84b70539009e0cb8b4b148a2ad40138ced1de600bc02fc59b1f02016c1bf800b04fd00be0c983e30399009e0cb8b4b148a2ad4334802703260f8c7028b1500ba123c08e84f9093600bc584405d925a3d9424a8b08804f1ba45228ab5174a2c3c9098471004e2c0c90e811d00b500be36e802e80b706cc3c84041814600de01b820703fa353201bcb47038e2d4a018c0d303263d32017c669039d00ae7028ec903bd00960c78cbd045a2c8200cc20b000600940178653041600c400c80610332038c0158d4703fa2d32015c20b004a00bc00c80310042194c0aa856f1cfe02c45d2872515c624b410180c6803300941058031004236d400c918b08e23dac5d2802f0ac600ac32986db0e061bf40cc80e318e605a41a38ab304f200dc6a481fd169d00de01b8763011219a40954031804a00bc2b1802b0ca6082c0cc80e3125a057403a4025841600c4012803d80123b1a012c025078d00c6105800323c100be105801524ae010a015c65320e10096012811b1b2d0096011921d049a118c08e80d3030213e40d1836b1536002c012402388fe0d9c13283690a861f5c184402184aa06d200ec54f1e22023a00bc03700e5005600a81970039005600a81c7016a347a00ac0411a4d00260ae8163012200241e98023002a00841058017095a00c436d803b03ae07443798cb7017a00bc2ae8079184e00ac0cf878f0faa11cc1ac403b80be06dc60d82931aa900c6078805f036e306c6aa823b0525005e00a80210416058c0b3848f1d2a03e200ac0910102021c0ae80151ee60dfc1358182802b02040438091002e00241f9811d1de20f7c71f820b07c6064c0ae816702c60d1c0f78199027203f46c78729002a1c3413a8247020e05bc4d88d9510ed005e04080230012024400f808702ba059c0b1834703de0664036811d000600c409c84ad051a03ec07e836d1e8a363c445801704ea029405780ed1b4e070c14c82470076061447f89ed10aa086409982410c7611dc60e403b8332219c3e38773044e03ca018c091049a0204778808702ba058c1bf80d70305008e0048091003e0204043815d023a05041348215009a00841b685430045008600180090122057408e8f8901d612a2004c091010e059c0b1827f0012082c01080310e163dcc066403180420024048819901fd00be36d8cb7182a314c64e847704a614fa010c091003e02040ae811d004203c42db802386fe0192010c0210012070410581630122021c13f8057003e02040ae8167068e06640118711007600f4018802f06fe3f5408b403184860474256806521ee16740188728807b090c05f811d0186096401e805b006206ec10d403b8122066422c800880470084004820b02c60244043827f00ae1884011803b01a206fc490403b82c60244043827f00ae008431080090416007c0ae8167022e01dc01780bb020d00be0e080910102021c017803b1fde38aa011c1630045016e32e8458807713bc075402f88d603aa010c0090416058c048808704fe015c0ae8167033200bc01d82970042016c02e8cfd0dde34da02ec20b00ba0f64027895723e1016e13f805704160a5c010805b08b1017e69281fb1a6d01766b981e71a75016e4ab80cf04b2197201dc02f0102021c0b381630012024413f8057003e05741a3819900b6116432a803b017e033c02e88ad064a2dda02ec0cf083a01b444f815113b500f606e80cb0079016e01780090122066422c80090416058c0488087003e02040ae81670332195401d80bf009e147c0bd404f970a1bbc5cf402f810e058c048802e8077181c10281a1062606ac829826f13424a2a017c27f0047015c017402183ae09d426a81608013058c048808704fe015c0108009004600be48c82211225008601181630122021c13f816703de066442c802101c6040442c8057003e02d401d862110ee00bc67d403b8006006c4ab80bf009d00860b180570122007c0b381ef0332008467c802f90c6088443e82ab1105008e0cc802f0076008c430404f816a065c69983d7171500ee01781630122021c13f80570012008c48b402f8122021c0b1827f00ae247401d802e809b0474069846304ce07bc0b1816b000a383408a403b8122000c1e983e50bd609940108d28805f04740e1800901162192011c091023a028c106815d139d0086045800901220c9442d400981220f4c132808b010e000c212802103ae076402c8c7319760824192802303ee3fd4109806f2246443c07a809901360a7c3c4878d0126084409687d1062e00bc5e98c0f02ba0024624402f891e09f436d86e70dda18846b68d6b055207b4715402381160f4c21280bf0a3e2dea010c091010200841e98265084a008c761801c804702441e98265084a00840408d27036e3b0c6a14021812210941e98265003e000c01180f50042049428f801d03ce38147b98d2b1a523264697863b0426074c67c865f1319008e048842507a60994045802318e600bc01d8e05003a01060db8d4280770f4c0f381251ac232845f480bf009e07dc7d9402f9a5634a4693801d1c0a3dcc0818d2f0c6a1b8c0be4023812210941e982650392197c11887eb013a26941928cba803b07ec0f38d1c8027004c41181b0802706a400981e08037006c2c88005003a) (ReplayFast.packedGroup 6 0xc1a4836d001a00441848081000a000c36980d5028e18342fc800907d200cc1b181931de2093400d81c922d604a411e804d0a9e1654331801d04e6057453b401d832a11ea00dc0110006006c8418e970b3a077200dc00d00220c24040800500061b4c06a81470c1a06e40b1804c801b00240088309006600340018199125a00141b581eb0406033a008c5b700120014001801d1e8a2e94416801b03ee38940948011231d006e0028009003a2e941a381cb0036066400f9063048a01844668a851b660374062401d800a007400d801f8ca600da00ec21d0471006e0048003125a03f40ae8163002200fa006c005003600740eb81d10019007603381c7032e2e3a00dc01b171a07f4578401b840e071c577400d8012000c496800503b6077407e815d02c60ae400881c7055d002600180db00a50016006802d00060664002801f002a0d1c01290cf125a00240ae8167003602fc1b58ba50a8e15c42d890830dd63af403a80210089006e00680050012007c00a80311cfe00940cc8347219e0fac040801506c63bc40b1804b0332000c49683470036080c065801d0cca06545fc401b8096066414084650036007641e801c804b06640018005003e0054496800d005a00246c7836d1e8a151c2a186cf02ba058c0b38075008a2b0c13a8021822e0a2c128824e803f0034016801f23420014029401f801a0024001801f02c6004200fc00d02ba0014001803f1259006e10180ca80230134900400d800a0142004c0050082005c2e68014800b000c0028199244900160018005033229cc1be40058c1a000c76891e10cbd000e08e803d004a00440068215048a08bc00480051e8a000c01c91a106da010c2a1802a8007006c008803d001a0854012811d048a08bc0028f450006084a00dc011007a003410a8025023a091411780051e8a00240c9800300363afc445801f001600840af80291b2e0792014c03d001a08540018025002204740048245045e001400d8f45043a2332010c11d0ef1007e00f811d06da1e8c07684aa8037066401c91c923420db478e8042801b004401e801b007a066402b800d049a0b3401e819900ae003405f846300420044012801f023a00a401a8e430166057c0274057804a015a010c025033200844314057845e082c00240238cbe3b7c5b14021807a004401080570416008a02bc03d049a0044012801f023a034c02c805b027209840768ca305b100860128199004200340678056801b034c2318011007a2e94012801f033204740bb800d050209c40ab85430952390c03b837f00be29cc173820e801b047423180d302ee099c5d285030ae20a2426d800d041e0b9c174806307ee0b6406b40578042066405f802900ae004401e850308c6009400f811d00ba00d403b815f02250176231803d0022140c144800b001a04747218ecb02be12dc0898a5d08f5015e008803d0a06118c012801f023a2a7401a8ecb14ba018a01ac5030512003488185490b36163c1e8847b14ae07ec52d40298012118c008803d174a0a0406c816503c9008601e801100370d9c2a1836900160dfc01e801108fe09940214011807a006c00480550021006e004803d0022196408640118022009401e81990202015c00480211b2e3ce40f78347003600a43109171006a05a4068816f10ee0a94110806880af00241e3401181a6118c2428025007a007c08e8011016619ac848401181a6118c2428057004a00f400f811d00da0044004871100ba13e40ab806b040101b602b813902b205fa008c057025200940698463090a0cdc01e801f023a3b241bf805d078e00440a1827b042a01dc70f92111c550096051803d004a00242e6815f0e161d64021402580120b5c0b480a3007a02342e68503004900f60f78905068e00f402388b7054a2a5a034c92306420424901403d8b9e002405b807d078d005e01e8069014600cc0b3801701fa363c386401782ce005c01e806906c608a2034c199044a0574004813512590136232866b0501005e0cc803304ca495c76c8ba506d629c40c385430d420134150892d02c605740b3870d0146038c639801711c6369c09982990c76350c2498c5c802f005c903405d80ba06b41168ad280bb290c0f38a3a805f189446e4027804e07f402e4027804e00bc02e82071a8901961098ad711990176013802f168a071c5a5402f804e00bc10581fd1aad00be1058b5c804f009c01780b5045a2d2a017c20b004e08b45ae402780d2009c032805d00da01bc7028ca703262ad41038d5f07c600bc67680711eca24b424a8c6280e3162455a848f023a13e424d8c63050639743cb877d0f76394477c8c230a0635c2037c06d00d2009c0328ab50b2247846cb8f390016468413b83e300de099c736822f000901b60138d330b223ce462891e1091e381464d80690326019455a806d042a055436d806f1c5633b40e786691a721bf469d406f823a027c1e58e9a80db01b402e4069804e019402e8ab500b634cc034806d840e34a2034c19908b2196469d405ba43a047402d827f001a002c1bf84b70a860d9c23d827080cb2b9456a856715b501760138b3b16aa159c2c8805d0fae0daa02ec1930b22159c5228ab523c2365c4b9811d00162be41b6827707c62d2c106818d149a104c5ac4027956a06b459d8a45032e2d2c0138b5b0a062c0c031819307c6)) (q (ReplayFast.packedGroup 4 0x1e0cc80dc800b00bc49b40018002000e0f789048003000405b800300fe090c0de80910b9e00141e3810f000e07847128123100a004a003c001016e000c03f8005021e173c04883c7048616b47f64003a4ce025c1908003008e000419e800f0f8223746c390111445000e001892c800b000405b80910c850006001892d0002001410a80070caa2e94767800323c20dcc0324007800a000c00091e10cb20122002c003000208540028ec7243a0152002c003125a010c00080050416058c101803a800b010c0028003000208540198ba506d615c41a4820b02ba058c0b3813b1586011413a828b04a22392002c0030146001416b870b1f02010a002c1670146000410a870d000a00cc7cd400580063b1c05186db02c600ea000c0030002028c002801702ce001c00a8e350e15001e2e68000800b00040518003000a478401b40058002028c00183091f02449a000c003000a00040b3815f000e47841e3800906fa0dec768921d0016196c12e8fa1001a04da004c00102ce000c002800723c20f1c00480110b5a2eac0ef4011a3c21834768865e801b3f8c19b4009837a24b400c8027078e2e940cc80230426080c17540078002059c02840018012001c00191e11d8e0002003c003125a0044006830902ba001c0cb8074801b002400883090066) (ReplayFast.packedGroup 2 0x68e22dc004800d02ea000c0028001000e002c08c40058012003c29180050642362c4668011060202946df88e88003003c0ba8007001600041058bea800b0b74023400180020012008c783008d003e0648046801b10c4023400b800218ca004c001126d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28225 : (runProg 6 (evenMask 217) (s28225,get4 s28225 0) p28225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h84 h88 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4185 u14 14) u63 63) u78 78) u127 127)
  have u81 := (R (R (R (R Z4186 u14 14) u63 63) u78 78) u127 127)
  have u33 := (R (R (R (R Z4187 u14 14) u63 63) u78 78) u127 127)
  have u97 := (R (R (R (R Z4188 u14 14) u63 63) u78 78) u127 127)
  have u39 := (R (R (R (R (R Z5171 u14 14) u63 63) u78 78) u103 103) u127 127)
  have good : Claims4 f s28225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1121 u24 24),(R (R Z5773 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1971,(R (R Z7229 u24 24) u88 88),Z1971,Z1971⟩,Z2770⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4848 u63 63) u127 127),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1370,Z6256,Z1370,Z1370⟩,⟨Z2180,(R Z7530 u64 64),Z2180,Z2180⟩,Z2959⟩,⟨⟨(R u80 Z394 80),(R (R Z5145 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1501 29),Z6756,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z7699,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3093⟩,⟨⟨(R u80 Z757 80),(R (R Z5463 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1815 u97 97),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2586 49),Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,(R (R Z5851 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u39 Z2032 39),(R Z7271 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2786⟩,⟨⟨(R u65 Z239 65),(R (R Z5058 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,(R (R Z6450 u24 24) u88 88),Z1411,Z1411⟩,⟨Z2233,Z7606,Z2233,Z2233⟩,Z2986⟩,⟨⟨(R u76 Z489 76),(R (R Z5175 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1556 29),(R (R Z6823 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z7736,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3196⟩,⟨⟨(R u84 Z920 84),(R (R Z5550 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1834,Z7040,Z1834,Z1834⟩,Z2626,Z3531⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨(R u93 Z1287 93),Z5998,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,(R (R Z7340 u24 24) u88 88),Z2049,Z2049⟩,Z2852⟩,⟨⟨(R Z298 u78 78),(R (R Z5092 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z6486 u24 24) u88 88),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u44 Z2254 44),(R (R Z7648 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3028⟩,⟨⟨(R u76 Z546 76),Z5229,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6848,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7768 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3310⟩,⟨⟨Z979,Z5645,Z979,Z979⟩,⟨(R Z1866 u108 108),(R (R Z7107 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2666,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4764 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z6120,Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R Z7376 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2890 u88 88)⟩,⟨⟨(R Z352 u103 103),(R (R Z5118 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R Z6626 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3056⟩,⟨⟨(R u76 Z599 76),Z5296,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1753,(R Z6882 u64 64),Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z7804,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3339⟩,⟨⟨(R u84 Z1039 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1950,Z7137,Z1950,Z1950⟩,(R u113 Z2726 113),Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3764,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1139,(R (R Z5785 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1975,(R (R Z7234 u24 24) u88 88),Z1975,Z1975⟩,Z2774⟩,⟨⟨(R u76 Z182 76),Z4861,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1383,Z6284,Z1383,Z1383⟩,⟨(R Z2185 u108 108),(R (R Z7568 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2967⟩,⟨⟨(R u1 Z408 1),(R (R Z5150 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z6774,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z7709,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5474,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u44 Z1820 44),Z6993,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u49 Z2590 49),Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5867 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u39 Z2036 39),(R (R Z7308 u24 24) u88 88),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2817⟩,⟨⟨(R Z272 u14 14),(R (R Z5063 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1417,(R (R Z6458 u24 24) u88 88),Z1417,Z1417⟩,⟨(R Z2237 u108 108),(R Z7631 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2990⟩,⟨⟨(R u76 Z501 76),(R (R Z5180 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1580 93),(R (R Z6827 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7743,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3205⟩,⟨⟨(R u84 Z924 84),Z5578,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1838 44),Z7051,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2650 u20 20),Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u81 81),Z6024,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2069,Z7345,Z2069,Z2069⟩,Z2868⟩,⟨⟨(R u39 Z309 39),(R (R Z5099 u14 14) u78 78),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1452,Z6496,Z1452,Z1452⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z7652 u24 24) u88 88),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3035⟩,⟨⟨Z551,(R (R Z5234 u63 63) u127 127),Z551,Z551⟩,⟨(R u80 Z1651 80),Z6857,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2511 113),Z7773,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u84 Z1018 84),Z5660,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7112 u24 24) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u84 Z2670 84),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4781,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1350,Z6180,Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z360,(R (R (R (R Z5126 u14 14) u63 63) u78 78) u127 127),Z360,Z360⟩,⟨(R u93 Z1488 93),Z6704,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u44 Z3066 44)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5310,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1760 u97 97),Z6895,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2552 113),(R Z7814 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3355⟩,⟨⟨(R u93 Z1070 93),Z5735,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,Z7146,Z1956,Z1956⟩,Z2747,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z5808,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1984 39),Z7248,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2778⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4873,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1401,Z6366,Z1401,Z1401⟩,⟨(R u44 Z2197 44),(R (R Z7573 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2975⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5156 u14 14) u63 63) u78 78) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1530 93),(R Z6805 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z7721,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5500,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1825,Z7007,Z1825,Z1825⟩,(R u113 Z2604 113),Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1197 u88 88),Z5958,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2040 39),Z7324,(R u39 Z2040 39),(R u39 Z2040 39)⟩,(R Z2836 u103 103)⟩,⟨⟨Z285,(R (R Z5069 u14 14) u78 78),Z285,Z285⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z6470 u24 24) u88 88),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2241,(R (R Z7637 u24 24) u88 88),Z2241,Z2241⟩,Z2995⟩,⟨⟨Z531,(R (R (R (R Z5186 u14 14) u63 63) u78 78) u127 127),Z531,Z531⟩,⟨(R u93 Z1593 93),Z6837,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2471 80),(R Z7747 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3209⟩,⟨⟨Z936,Z5601,Z936,Z936⟩,⟨Z1850,(R (R Z7095 u24 24) u88 88),Z1850,Z1850⟩,(R Z2654 u20 20),Z3581⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4755 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z6046,Z1322,Z1322⟩,⟨Z2075,Z7357,Z2075,Z2075⟩,Z2874⟩,⟨⟨Z332,(R (R Z5103 u14 14) u78 78),Z332,Z332⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6536,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z7657 u24 24) u88 88),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3047 u127 127)⟩,⟨⟨Z557,(R (R Z5246 u63 63) u127 127),Z557,Z557⟩,⟨Z1725,Z6861,Z1725,Z1725⟩,⟨Z2522,Z7784,Z2522,Z2522⟩,Z3318⟩,⟨⟨(R u84 Z1025 84),(R (R Z5671 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7119,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u84 Z2674 84),Z3635⟩⟩,⟨⟨⟨Z154,Z4823,Z154,Z154⟩,⟨Z1355,Z6196,Z1355,Z1355⟩,⟨Z2136,(R (R Z7503 u24 24) u88 88),Z2136,Z2136⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5135 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z6723,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z7683 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3079⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5433,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z6924,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z7834,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3392⟩,⟨⟨(R u93 Z1083 93),Z5740,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R Z7169 u64 64),Z1962,Z1962⟩,Z2754,Z3725⟩⟩⟩,⟨⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z1148,(R (R Z5842 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u39 Z2001 39),Z7259,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2782⟩,⟨⟨(R u65 Z226 65),(R (R Z4888 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R Z6398 u64 64),Z1407,Z1407⟩,⟨Z2229,Z7589,Z2229,Z2229⟩,Z2982⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5162 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1552 u78 78),(R (R Z6818 u24 24) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2383 45),(R Z7731 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z901,(R (R Z5507 u63 63) u127 127),Z901,Z901⟩,⟨(R u44 Z1829 44),Z7014,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2614 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,Z5988,Z1254,Z1254⟩,⟨Z2045,(R (R Z7335 u24 24) u88 88),Z2045,Z2045⟩,Z2840⟩,⟨⟨(R Z294 u78 78),(R (R Z5088 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1443,(R (R Z6478 u24 24) u88 88),Z1443,Z1443⟩,⟨(R u44 Z2247 44),(R (R Z7643 u24 24) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z2999⟩,⟨⟨(R u76 Z542 76),(R (R Z5190 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6842,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z7760,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3304⟩,⟨⟨(R u84 Z968 84),(R (R Z5616 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1857,Z7099,Z1857,Z1857⟩,Z2662,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4759 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,Z6070,Z1330,Z1330⟩,⟨(R Z2079 u103 103),Z7367,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2883⟩,⟨⟨(R Z348 u103 103),(R (R Z5112 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1468 29),Z6592,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z7662 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z5276 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1737 u33 33),Z6874,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2526 49),Z7794,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3324⟩,⟨⟨(R u84 Z1035 84),Z5702,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1943,Z7128,Z1943,Z1943⟩,(R u113 Z2713 113),Z3642⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4835,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1360,Z6240,Z1360,Z1360⟩,⟨Z2156,(R (R Z7508 u24 24) u88 88),Z2156,Z2156⟩,Z2946⟩,⟨⟨Z383,(R (R Z5139 u14 14) u78 78),Z383,Z383⟩,⟨(R u93 Z1496 93),Z6743,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z7689,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3085⟩,⟨⟨(R Z746 u16 16),Z5455,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1800,(R (R Z6973 u24 24) u88 88),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z7841 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3418⟩,⟨⟨Z1114,Z5750,Z1114,Z1114⟩,⟨Z1966,(R (R Z7215 u24 24) u88 88),Z1966,Z1966⟩,Z2763,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,Z5776,Z1127,Z1127⟩,⟨Z1972,(R (R Z7230 u24 24) u88 88),Z1972,Z1972⟩,Z2771⟩,⟨⟨(R u76 Z176 76),Z4852,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1380,Z6260,Z1380,Z1380⟩,⟨Z2182,Z7537,Z2182,Z2182⟩,Z2961⟩,⟨⟨(R u80 Z397 80),(R (R Z5146 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1502 29),Z6759,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z7703,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3096⟩,⟨⟨(R u80 Z758 80),Z5466,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6984,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2587 49),Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,(R (R Z5861 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u39 Z2033 39),Z7278,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2787⟩,⟨⟨Z244,(R (R Z5060 u14 14) u78 78),Z244,Z244⟩,⟨Z1412,(R (R Z6452 u24 24) u88 88),Z1412,Z1412⟩,⟨Z2234,Z7610,Z2234,Z2234⟩,Z2987⟩,⟨⟨Z495,(R (R Z5176 u14 14) u78 78),Z495,Z495⟩,⟨(R u29 Z1564 29),(R (R Z6824 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7738,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3197⟩,⟨⟨(R u84 Z921 84),Z5556,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u44 Z1835 44),(R (R Z7041 u24 24) u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2628,Z3534⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u93 Z1292 93),Z6006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2050,(R (R Z7341 u24 24) u88 88),Z2050,Z2050⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z299 u78 78),(R (R Z5093 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u84 Z1448 84),(R (R Z6488 u24 24) u88 88),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 Z2256 44),(R (R Z7649 u24 24) u88 88),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3029⟩,⟨⟨(R u76 Z547 76),Z5231,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u80 Z1638 80),Z6850,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),Z7770,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3311 u127 127)⟩,⟨⟨Z980,Z5650,Z980,Z980⟩,⟨(R Z1868 u108 108),(R (R Z7108 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u84 Z2667 84),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4765 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,(R (R Z6122 u24 24) u88 88),Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z7383,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2891 u88 88)⟩,⟨⟨Z353,(R (R Z5123 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1485 93),(R Z6628 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z7673 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5304,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1755,(R (R Z6889 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7805,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3341⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5718,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1951,Z7139,Z1951,Z1951⟩,Z2731,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,(R (R Z5787 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1976,(R (R Z7236 u24 24) u88 88),Z1976,Z1976⟩,Z2775⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4864,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1395,(R (R Z6354 u24 24) u88 88),Z1395,Z1395⟩,⟨(R Z2186 u108 108),(R (R Z7569 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2968⟩,⟨⟨(R u65 Z434 65),(R (R Z5153 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),(R Z6778 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z7710,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5491,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1821,Z6995,Z1821,Z1821⟩,(R u49 Z2591 49),Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,(R (R Z5870 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u39 Z2037 39),Z7311,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2820⟩,⟨⟨Z276,(R (R Z5064 u14 14) u78 78),Z276,Z276⟩,⟨Z1420,(R (R Z6460 u24 24) u88 88),Z1420,Z1420⟩,⟨(R Z2238 u108 108),(R (R Z7633 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2991⟩,⟨⟨Z505,(R (R Z5181 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1581 93),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z7744,Z2435,Z2435⟩,Z3206⟩,⟨⟨Z926,(R (R Z5580 u63 63) u127 127),Z926,Z926⟩,⟨Z1845,(R (R Z7056 u24 24) u88 88),Z1845,Z1845⟩,(R Z2651 u20 20),Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4751 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z6026 u64 64),Z1307,Z1307⟩,⟨Z2070,Z7351,Z2070,Z2070⟩,Z2869⟩,⟨⟨(R u39 Z310 39),(R (R Z5100 u14 14) u78 78),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6500,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z7654 u24 24) u88 88),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3041⟩,⟨⟨Z554,Z5240,Z554,Z554⟩,⟨(R Z1654 u88 88),Z6858,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z7774,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u84 Z1019 84),Z5661,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1905 109),(R (R Z7113 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2671,Z3619⟩⟩,⟨⟨⟨Z139,(R (R Z4783 u63 63) u127 127),Z139,Z139⟩,⟨Z1351,(R (R Z6186 u24 24) u88 88),Z1351,Z1351⟩,⟨(R u109 Z2122 109),(R Z7500 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z366,(R (R Z5127 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1489 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z7678 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3067⟩,⟨⟨Z618,(R (R Z5311 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1761 u97 97),Z6909,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2553 113),Z7815,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3357⟩,⟨⟨(R u93 Z1076 93),Z5736,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z7148,Z1957,Z1957⟩,Z2748,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R (R Z5813 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1987 39),Z7251,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2779⟩,⟨⟨Z194,(R (R Z4875 u63 63) u127 127),Z194,Z194⟩,⟨Z1403,Z6368,Z1403,Z1403⟩,⟨(R u44 Z2198 44),(R (R Z7574 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2976⟩,⟨⟨(R u65 Z452 65),(R (R Z5158 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1531 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R Z7722 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5503,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u44 Z1826 44),Z7010,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2605 113),Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1198 u88 88),Z5976,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R (R Z7332 u24 24) u88 88),Z2041,Z2041⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z286,(R (R Z5070 u14 14) u78 78),Z286,Z286⟩,⟨Z1440,(R (R Z6472 u24 24) u88 88),Z1440,Z1440⟩,⟨(R u44 Z2243 44),(R (R Z7639 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z2996⟩,⟨⟨(R Z536 u12 12),(R (R Z5187 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1604 u127 127),(R Z6838 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2476 80),Z7754,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3301⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5605,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1851,Z7096,Z1851,Z1851⟩,Z2659,Z3582⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4756 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,(R (R Z6054 u24 24) u88 88),Z1323,Z1323⟩,⟨Z2076,(R Z7361 u64 64),Z2076,Z2076⟩,Z2877⟩,⟨⟨Z340,(R (R Z5105 u14 14) u78 78),Z340,Z340⟩,⟨(R u84 Z1457 84),Z6546,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2297 45),(R (R Z7658 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3048 u127 127)⟩,⟨⟨Z558,Z5251,Z558,Z558⟩,⟨(R Z1734 u33 33),(R Z6862 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2523 49),Z7785,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩,⟨⟨(R u84 Z1029 84),Z5690,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1924,Z7120,Z1924,Z1924⟩,Z2675,Z3637⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4825 u63 63) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1356,Z6200,Z1356,Z1356⟩,⟨(R u44 Z2150 44),(R (R Z7504 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5136 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3080⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5441,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1770 39),(R (R Z6947 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),(R Z7836 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩,⟨⟨(R u93 Z1088 93),Z5741,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1963,Z7170,Z1963,Z1963⟩,Z2755,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z5844,Z1167,Z1167⟩,⟨(R u39 Z2002 39),(R Z7264 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2783⟩,⟨⟨(R u65 Z227 65),(R (R Z4900 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1408,(R (R Z6402 u24 24) u88 88),Z1408,Z1408⟩,⟨Z2230,Z7592,Z2230,Z2230⟩,Z2983⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5163 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1553,(R (R Z6819 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7732 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5508 u63 63) u127 127),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1830,(R Z7015 u64 64),Z1830,Z1830⟩,(R u113 Z2615 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),Z5990,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,(R (R Z7337 u24 24) u88 88),Z2046,Z2046⟩,Z2841⟩,⟨⟨(R Z295 u78 78),(R (R Z5089 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1444 84),(R (R Z6480 u24 24) u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2248 44),(R (R Z7644 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3003⟩,⟨⟨(R u76 Z543 76),(R (R (R (R Z5191 u14 14) u63 63) u78 78) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6843,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z7762 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3305⟩,⟨⟨(R u84 Z969 84),Z5633,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1860,Z7101,Z1860,Z1860⟩,(R u84 Z2663 84),Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4761 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1332,Z6078,Z1332,Z1332⟩,⟨(R Z2080 u103 103),(R Z7369 u64 64),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2887⟩,⟨⟨(R Z349 u103 103),(R (R Z5113 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1470 29),Z6596,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),(R (R Z7663 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨(R u76 Z594 76),Z5283,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1749,Z6875,Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z7795 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3326⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5706 u63 63) u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1946,Z7129,Z1946,Z1946⟩,(R u113 Z2714 113),Z3644⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4836,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1362,(R (R Z6246 u24 24) u88 88),Z1362,Z1362⟩,⟨Z2170,(R (R Z7509 u24 24) u88 88),Z2170,Z2170⟩,Z2947⟩,⟨⟨(R u80 Z384 80),(R (R Z5141 u14 14) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1497 93),Z6746,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z7694,Z2329,Z2329⟩,Z3087⟩,⟨⟨(R Z747 u16 16),Z5458,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6974 u24 24) u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),(R Z7842 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3422⟩,⟨⟨(R Z1117 u24 24),(R (R Z5751 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1967,Z7219,Z1967,Z1967⟩,Z2764,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z5777,Z1128,Z1128⟩,⟨Z1973,(R (R Z7232 u24 24) u88 88),Z1973,Z1973⟩,Z2772⟩,⟨⟨(R u84 Z179 84),(R (R Z4858 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1381,Z6262,Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R Z7538 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2962⟩,⟨⟨(R Z402 u88 88),(R (R (R (R Z5147 u14 14) u63 63) u78 78) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1504 29),(R Z6763 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z7704 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u80 Z759 80),Z5471,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1818,(R Z6991 u64 64),Z1818,Z1818⟩,(R u49 Z2588 49),Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,(R (R Z5865 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u39 Z2034 39),(R Z7282 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u39 Z2797 39)⟩,⟨⟨Z247,(R (R Z5061 u14 14) u78 78),Z247,Z247⟩,⟨Z1413,(R (R Z6454 u24 24) u88 88),Z1413,Z1413⟩,⟨Z2235,(R Z7611 u64 64),Z2235,Z2235⟩,Z2988⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z5177 u14 14) u63 63) u78 78) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1565 29),(R (R Z6825 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R Z7740 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3199⟩,⟨⟨(R u84 Z922 84),Z5568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1836 44),Z7044,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2645,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z6012,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2067,Z2067⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z300,(R (R Z5095 u14 14) u78 78),Z300,Z300⟩,⟨(R u76 Z1449 76),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2259 44),(R (R Z7650 u24 24) u88 88),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3033⟩,⟨⟨(R u76 Z548 76),Z5232,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u80 Z1642 80),Z6851,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2507 113),Z7771,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3312 u127 127)⟩,⟨⟨(R Z988 u81 81),Z5657,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1869 u108 108),(R (R Z7109 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2668,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4766 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,(R (R Z6124 u24 24) u88 88),Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z7386,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2892 u88 88)⟩,⟨⟨Z354,(R (R Z5124 u14 14) u78 78),Z354,Z354⟩,⟨(R u93 Z1486 93),Z6656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z7674 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3061⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5307,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1756,Z6890,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z7806,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3351⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5721,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1953,Z7141,Z1953,Z1953⟩,Z2734,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z5800,Z1141,Z1141⟩,⟨(R u39 Z1982 39),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2776⟩,⟨⟨(R u76 Z185 76),Z4865,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1396,(R (R Z6356 u24 24) u88 88),Z1396,Z1396⟩,⟨(R Z2188 u108 108),(R (R Z7570 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2970⟩,⟨⟨(R u65 Z440 65),(R (R Z5154 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z7711 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3104 u108 108)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5492,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1822,Z7001,Z1822,Z1822⟩,(R u113 Z2602 113),Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u88 88),(R (R Z5907 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2038 39),Z7318,(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z277,(R (R Z5066 u14 14) u78 78),Z277,Z277⟩,⟨Z1426,(R (R Z6462 u24 24) u88 88),Z1426,Z1426⟩,⟨(R Z2239 u108 108),(R (R Z7634 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2993⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z5182 u14 14) u63 63) u78 78) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1590 93),Z6829,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7745,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3207⟩,⟨⟨Z927,(R (R Z5585 u63 63) u127 127),Z927,Z927⟩,⟨Z1847,Z7060,Z1847,Z1847⟩,(R Z2652 u20 20),Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4753 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1315,Z6030,Z1315,Z1315⟩,⟨Z2072,Z7353,Z2072,Z2072⟩,Z2871⟩,⟨⟨(R u39 Z320 39),(R (R (R (R Z5101 u14 14) u63 63) u78 78) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u84 Z1454 84),Z6524,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z7655 u24 24) u88 88),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3045⟩,⟨⟨Z555,Z5244,Z555,Z555⟩,⟨Z1712,Z6859,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R Z7775 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3316⟩,⟨⟨(R u84 Z1023 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1906 109),(R (R Z7116 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2672 84),Z3620⟩⟩,⟨⟨⟨Z141,Z4810,Z141,Z141⟩,⟨Z1353,(R (R Z6188 u24 24) u88 88),Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z5131 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1490 93),Z6720,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z7680 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5312 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1762 u97 97),(R (R Z6920 u24 24) u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7816 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3359⟩,⟨⟨(R u93 Z1077 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z7150,Z1960,Z1960⟩,Z2749,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R (R Z5815 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1996 39),(R Z7256 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2780⟩,⟨⟨(R u1 Z195 1),Z4886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,Z6392,Z1404,Z1404⟩,⟨(R u44 Z2199 44),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2978⟩,⟨⟨Z455,(R (R Z5159 u14 14) u78 78),Z455,Z455⟩,⟨(R u93 Z1533 93),Z6813,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2381 u78 78),(R Z7729 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5505 u63 63) u127 127),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u44 Z1827 44),Z7011,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2612 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),(R (R Z5982 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2042,(R (R Z7333 u24 24) u88 88),Z2042,Z2042⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z289,(R (R Z5071 u14 14) u78 78),Z289,Z289⟩,⟨(R u84 Z1441 84),(R (R Z6474 u24 24) u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2244 44),(R (R Z7641 u24 24) u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z2997⟩,⟨⟨(R u76 Z539 76),(R (R Z5188 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1606,Z6839,Z1606,Z1606⟩,⟨(R u80 Z2477 80),Z7756,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3302⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5606,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1854,Z7097,Z1854,Z1854⟩,Z2660,Z3585⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4757 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R (R Z6056 u24 24) u88 88),Z1327,Z1327⟩,⟨(R Z2077 u103 103),Z7362,(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2878⟩,⟨⟨Z343,(R (R Z5108 u14 14) u78 78),Z343,Z343⟩,⟨(R u76 Z1458 76),Z6552,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2299 45),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3049⟩,⟨⟨Z564,Z5252,Z564,Z564⟩,⟨(R Z1735 u33 33),Z6869,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2524 49),(R Z7786 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨(R u84 Z1030 84),Z5695,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1937,Z7125,Z1937,Z1937⟩,(R u49 Z2682 49),Z3639⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4829,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1357,Z6224,Z1357,Z1357⟩,⟨(R u44 Z2151 44),(R (R Z7506 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u113 Z2939 113)⟩,⟨⟨Z380,(R (R (R (R Z5137 u14 14) u63 63) u78 78) u127 127),Z380,Z380⟩,⟨(R u93 Z1494 93),Z6737,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3082⟩,⟨⟨Z724,(R (R Z5453 u63 63) u127 127),Z724,Z724⟩,⟨(R Z1789 u33 33),(R (R Z6959 u24 24) u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2558 113),(R Z7839 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3413⟩,⟨⟨(R Z1091 u81 81),Z5747,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1964,(R (R Z7176 u24 24) u88 88),Z1964,Z1964⟩,Z2757,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1169 u24 24),Z5845,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2030,Z7266,Z2030,Z2030⟩,Z2784⟩,⟨⟨(R u65 Z232 65),Z4901,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R (R Z6404 u24 24) u88 88),Z1409,Z1409⟩,⟨Z2231,(R Z7596 u64 64),Z2231,Z2231⟩,Z2984⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5164 u14 14) u63 63) u78 78) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z6820 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z7733,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5514,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u44 Z1832 44),Z7024,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2616 113),Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),Z5992,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,(R (R Z7338 u24 24) u88 88),Z2047,Z2047⟩,Z2843⟩,⟨⟨Z296,(R (R Z5090 u14 14) u78 78),Z296,Z296⟩,⟨(R u76 Z1445 76),(R (R Z6482 u24 24) u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2250 44),(R (R Z7646 u24 24) u88 88),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3009⟩,⟨⟨(R u76 Z544 76),(R (R (R (R Z5192 u14 14) u63 63) u78 78) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6845,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R Z7765 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3307⟩,⟨⟨(R u84 Z970 84),Z5635,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1863,Z7103,Z1863,Z1863⟩,(R u84 Z2664 84),Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4762 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R Z6098 u64 64),Z1341,Z1341⟩,⟨(R Z2081 u103 103),Z7371,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z5114 u14 14) u63 63) u78 78) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1474 29),Z6606,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R (R Z7664 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3054⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5284 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1751,(R Z6877 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R Z7796 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5711,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1947,Z7131,Z1947,Z1947⟩,(R u113 Z2719 113),Z3647⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4842,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1368,(R (R Z6248 u24 24) u88 88),Z1368,Z1368⟩,⟨Z2171,(R (R Z7510 u24 24) u88 88),Z2171,Z2171⟩,Z2950⟩,⟨⟨Z386,(R (R Z5142 u14 14) u78 78),Z386,Z386⟩,⟨(R u93 Z1498 93),(R Z6747 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R Z7696 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3089⟩,⟨⟨(R Z748 u16 16),Z5460,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6979 u24 24) u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),(R Z7850 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3427⟩,⟨⟨(R Z1118 u24 24),(R (R Z5752 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1968,(R (R Z7227 u24 24) u88 88),Z1968,Z1968⟩,Z2768,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1138,(R (R Z5778 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1974,(R (R Z7233 u24 24) u88 88),Z1974,Z1974⟩,Z2773⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4859,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1382,Z6278,Z1382,Z1382⟩,⟨(R Z2184 u108 108),(R (R Z7567 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2965⟩,⟨⟨Z406,(R (R Z5148 u14 14) u78 78),Z406,Z406⟩,⟨(R u29 Z1505 29),(R (R Z6767 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z7706,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3101 u108 108)⟩,⟨⟨Z776,(R (R Z5472 u63 63) u127 127),Z776,Z776⟩,⟨Z1819,Z6992,Z1819,Z1819⟩,(R u49 Z2589 49),Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,Z5866,Z1192,Z1192⟩,⟨(R u39 Z2035 39),(R Z7291 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z2809 u63 63)⟩,⟨⟨Z263,(R (R Z5062 u14 14) u78 78),Z263,Z263⟩,⟨Z1414,(R (R Z6456 u24 24) u88 88),Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z7618,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2989⟩,⟨⟨(R u76 Z500 76),(R (R Z5179 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1567 29),(R (R Z6826 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z7742,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3202⟩,⟨⟨(R u84 Z923 84),Z5569,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,Z7045,Z1837,Z1837⟩,Z2649,Z3542⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),Z6020,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,Z7344,Z2068,Z2068⟩,Z2867⟩,⟨⟨Z308,(R (R Z5098 u14 14) u78 78),Z308,Z308⟩,⟨(R u76 Z1451 76),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2263 44),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3034⟩,⟨⟨Z550,Z5233,Z550,Z550⟩,⟨(R u80 Z1648 80),(R Z6855 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2508 113),Z7772,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u84 Z1017 84),Z5659,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1870 u108 108),(R (R Z7110 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u84 Z2669 84),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4767 u14 14) u63 63) u78 78) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z6138,Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z7395,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2893⟩,⟨⟨Z357,(R (R Z5125 u14 14) u78 78),Z357,Z357⟩,⟨(R u93 Z1487 93),Z6680,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z7676 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5309 u63 63) u127 127),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1759 u97 97),Z6891,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7807 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3352⟩,⟨⟨(R u29 Z1044 29),Z5723,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1954,Z7143,Z1954,Z1954⟩,Z2742,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),(R (R Z5801 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1983 39),Z7240,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2777⟩,⟨⟨(R u84 Z186 84),Z4872,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1400,Z6360,Z1400,Z1400⟩,⟨Z2189,(R (R Z7572 u24 24) u88 88),Z2189,Z2189⟩,Z2973⟩,⟨⟨(R u65 Z441 65),(R (R Z5155 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1528 93),Z6801,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z7720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5493 u63 63) u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u44 Z1823 44),Z7003,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2603 113),Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u88 88),Z5954,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2039 39),(R (R Z7320 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z2835 u127 127)⟩,⟨⟨Z283,(R (R Z5067 u14 14) u78 78),Z283,Z283⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z6464 u24 24) u88 88),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2240 u108 108),(R (R Z7635 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2994⟩,⟨⟨Z512,(R (R Z5183 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1591 93),Z6831,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2470 80),Z7746,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3208⟩,⟨⟨(R Z934 u81 81),Z5592,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1848,(R (R Z7083 u24 24) u88 88),Z1848,Z1848⟩,(R Z2653 u20 20),Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4754 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,Z6038,Z1321,Z1321⟩,⟨Z2073,Z7356,Z2073,Z2073⟩,Z2872⟩,⟨⟨Z329,(R (R Z5102 u14 14) u78 78),Z329,Z329⟩,⟨(R u76 Z1455 76),Z6528,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z7656 u24 24) u88 88),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R Z3046 u127 127)⟩,⟨⟨Z556,Z5245,Z556,Z556⟩,⟨Z1723,Z6860,Z1723,Z1723⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7783,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3317⟩,⟨⟨(R u84 Z1024 84),Z5669,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1917 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u84 Z2673 84),Z3633⟩⟩,⟨⟨⟨Z148,(R (R Z4812 u63 63) u127 127),Z148,Z148⟩,⟨Z1354,Z6192,Z1354,Z1354⟩,⟨(R Z2133 u97 97),(R (R Z7502 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5134 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),Z6722,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5432,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1763 u97 97),Z6923,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩,⟨⟨(R u93 Z1082 93),Z5739,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1961,(R Z7151 u64 64),Z1961,Z1961⟩,Z2750,Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3799,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1147 u88 88),(R (R Z5816 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1999 39),Z7257,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2781⟩,⟨⟨(R u65 Z221 65),Z4887,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z6396,Z1406,Z1406⟩,⟨Z2209,Z7580,Z2209,Z2209⟩,Z2979⟩,⟨⟨Z459,(R (R Z5161 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1535 93),(R Z6817 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z7730,Z2382,Z2382⟩,Z3158⟩,⟨⟨Z883,Z5506,Z883,Z883⟩,⟨Z1828,Z7013,Z1828,Z1828⟩,(R u113 Z2613 113),Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R (R Z5984 u24 24) u88 88),Z1200,Z1200⟩,⟨Z2044,(R (R Z7334 u24 24) u88 88),Z2044,Z2044⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z292,(R (R (R (R Z5072 u14 14) u63 63) u78 78) u127 127),Z292,Z292⟩,⟨(R u76 Z1442 76),(R (R Z6476 u24 24) u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2245 44),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z2998⟩,⟨⟨(R u76 Z541 76),(R (R (R (R Z5189 u14 14) u63 63) u78 78) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6840,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2481 80),(R Z7758 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3303⟩,⟨⟨(R u84 Z967 84),Z5611,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1856,Z7098,Z1856,Z1856⟩,(R u84 Z2661 84),Z3586⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4758 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,Z6066,Z1329,Z1329⟩,⟨(R Z2078 u103 103),Z7364,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2880⟩,⟨⟨Z347,(R (R Z5111 u14 14) u78 78),Z347,Z347⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z6568 u64 64),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2300 45),(R (R Z7661 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5257 u63 63) u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1736 u33 33),(R Z6873 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2525 49),(R Z7790 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3322⟩,⟨⟨(R u84 Z1031 84),Z5699,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1940,Z7126,Z1940,Z1940⟩,(R u113 Z2708 113),Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4831,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1359,Z6228,Z1359,Z1359⟩,⟨(R u44 Z2152 44),(R (R Z7507 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2942⟩,⟨⟨(R u80 Z381 80),(R (R Z5138 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1495 93),Z6740,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z7688,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3083⟩,⟨⟨(R Z745 u16 16),Z5454,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1799,(R (R Z6972 u24 24) u88 88),Z1799,Z1799⟩,⟨Z2575,Z7840,Z2575,Z2575⟩,Z3417⟩,⟨⟨Z1095,(R (R Z5749 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1965,(R (R Z7203 u24 24) u88 88),Z1965,Z1965⟩,Z2762,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),(R (R Z5849 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2031 39),Z7269,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2785⟩,⟨⟨(R u65 Z233 65),(R (R Z4902 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,Z6416,Z1410,Z1410⟩,⟨Z2232,(R Z7604 u64 64),Z2232,Z2232⟩,Z2985⟩,⟨⟨(R u76 Z488 76),(R (R Z5174 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1555 29),(R (R Z6821 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7735,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3195⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5526,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u44 Z1833 44),(R Z7026 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2617 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z5996,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,(R (R Z7339 u24 24) u88 88),Z2048,Z2048⟩,Z2846⟩,⟨⟨(R Z297 u78 78),(R (R Z5091 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1446,(R (R Z6484 u24 24) u88 88),Z1446,Z1446⟩,⟨(R u44 Z2253 44),(R (R Z7647 u24 24) u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3023⟩,⟨⟨(R u76 Z545 76),Z5213,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6847 u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7767 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3308⟩,⟨⟨(R u84 Z971 84),Z5644,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1865 u108 108),Z7105,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2665,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4763 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,Z6118,Z1342,Z1342⟩,⟨Z2082,Z7375,Z2082,Z2082⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z351 u103 103),(R (R Z5117 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1483 29),Z6620,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R (R Z7665 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5295,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1752,(R Z6880 u64 64),Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z7803,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3335⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5714,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1948,(R Z7136 u64 64),Z1948,Z1948⟩,(R u113 Z2720 113),Z3649⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4845,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1369,Z6252,Z1369,Z1369⟩,⟨Z2179,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2179,Z2179⟩,Z2958⟩,⟨⟨(R u80 Z388 80),(R (R Z5144 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1499 93),(R (R Z6752 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z7697,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3091⟩,⟨⟨(R u80 Z755 80),Z5461,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6980 u24 24) u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R Z7852 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩,⟨⟨(R Z1119 u24 24),Z5757,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,(R (R Z7228 u24 24) u88 88),Z1969,Z1969⟩,Z2769,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28225 ok28225)
