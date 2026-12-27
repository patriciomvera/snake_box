import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155906297886) (lf 57349) (lf 57349)) (node (lf 1324114368627269638) (lf 1605700) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1925323) (lf 3514795)) (node (node (lf 11476787339) (lf 95669054717996) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 118211661586583) (lf 3375457)) (node (node (lf 97316511015053) (lf 9371900852629469298742) (lf 97316511015053) (lf 97316511015053)) (lf 9076626847213796245654) (lf 16443580645) (lf 105562780467216)) (node (node (lf 118208171548823) (lf 114358605185036) (lf 118208171548823) (lf 118208171548823)) (lf 12819292335) (lf 7852679219) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 7822284265248361283614) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 108862657576996) (lf 11745452171) (lf 11745452171)) (lf 16040730823) (lf 3473693)) (node (node (lf 86321394720901) (lf 7896107278036934131756) (lf 86321394720901) (lf 86321394720901)) (lf 12282405043) (lf 1827027) (lf 3162487)) (node (node (lf 10134659219) (lf 9371909876321398472788) (lf 10134659219) (lf 10134659219)) (lf 12953526453) (lf 6912794663) (lf 9371729694952907980816)) (node (node (lf 7896026205551422750854) (lf 114358739402766) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 869299194305118384) (lf 16443416757) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 1409068) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 9076734929752535203888) (lf 103915728511117) (lf 103915728511117)) (lf 5436416017) (lf 3391789)) (node (node (lf 87420906365067) (lf 7822284274044454305838) (lf 87420906365067) (lf 87420906365067)) (lf 93089501971846011145191444) (lf 1843423) (lf 3383707)) (node (node (lf 99516339626131) (lf 96766150443016) (lf 99516339626131) (lf 99516339626131)) (lf 4362575925) (lf 15638257865) (lf 85772107743256)) (node (node (lf 156132597465100) (lf 91269531746326) (lf 156132597465100) (lf 156132597465100)) (lf 13490512007) (lf 140204310421687) (lf 7895981168451274506268))) (node (node (node (lf 84122371432583) (lf 109964048269376) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524510375) (lf 134153707094086) (lf 97318524510375) (lf 97318524510375)) (lf 1744981) (lf 3408193)) (node (node (lf 6420178585566483398790) (lf 7896071253637961613364) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 31339772796951) (lf 843877) (lf 6641530507245635469328)) (node (node (lf 7822230220957683957892) (lf 7674485122781442850828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 864795044384964764) (lf 15906717924) (lf 123155503644696)) (node (node (lf 104464276177038) (lf 1359910) (lf 104464276177038) (lf 104464276177038)) (lf 114912455614661) (lf 208914994790460) (lf 9371810766343270563868)))) (node (node (node (node (lf 1204357) (lf 94568603549726) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 114362497499206) (lf 127005875364007) (lf 127005875364007)) (lf 7315480589) (lf 3326217)) (node (node (lf 15944059559947) (lf 98967589650476) (lf 15944059559947) (lf 15944059559947)) (lf 97318524526737) (lf 999917328870719638) (lf 3514795)) (node (node (lf 97316510998665) (lf 7822320312737077985344) (lf 97316510998665) (lf 97316510998665)) (lf 35737953558581) (lf 15906676933) (lf 123154966773776)) (node (node (lf 100615985488019) (lf 82472901722126) (lf 100615985488019) (lf 100615985488019)) (lf 17114325167) (lf 1108019665060905138) (lf 7822284261949826400280))) (node (node (node (lf 11074117765) (lf 7896161313535881281566) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 101166210285606) (lf 26941055082509) (lf 26941055082509)) (lf 13624729743) (lf 3408159)) (node (node (lf 702640716170477700) (lf 9371900847131911159852) (lf 702640716170477700) (lf 702640716170477700)) (lf 16308953267) (lf 15101305045) (lf 3342711)) (node (node (lf 14161436819) (lf 5239505895649074839560) (lf 14161436819) (lf 14161436819)) (lf 516157) (lf 16577847527) (lf 9371756716550672252944)) (node (node (lf 31337759301641) (lf 96766955749396) (lf 31337759301641) (lf 31337759301641)) (lf 117111478853765) (lf 13798732086116386258998) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 8707746009480191049784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027399313) (lf 3195187)) (node (node (lf 96216999387271) (lf 7896107279136445759534) (lf 96216999387271) (lf 96216999387271)) (lf 99517816152213) (lf 14967038111) (lf 3506559)) (node (node (lf 99516339658901) (lf 1114120) (lf 99516339658901) (lf 99516339658901)) (lf 4094074925) (lf 7315742763) (lf 7822122132363240767512)) (node (node (lf 103914386137229) (lf 130851950936086) (lf 103914386137229) (lf 103914386137229)) (lf 1035945575462789254) (lf 2023669) (lf 7895990175650529263644))) (node (node (node (lf 110510650499205) (lf 139650862661696) (lf 110510650499205) (lf 110510650499205)) (lf 131404458762415) (lf 1531287650685304852) (lf 3547567)) (node (node (lf 44531361898509) (lf 116560312827956) (lf 44531361898509) (lf 44531361898509)) (lf 65424633258007) (lf 1925349) (lf 9371648630159615164432)) (node (node (lf 47830836387863) (lf 96766418878476) (lf 47830836387863) (lf 47830836387863)) (lf 4362592287) (lf 15906668716) (lf 7084324427007554584600)) (node (node (lf 999903581552427150) (lf 108863462883376) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595147913) (lf 1720444884026638398) (lf 9371900838335818137628)))) (node (node (node (node (lf 80273610948740) (lf 8264925058224903012382) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052375686) (lf 127557308317776) (lf 126456052375686) (lf 126456052375686)) (lf 7315431437) (lf 3408145)) (node (node (lf 1946296333) (lf 7896026213243641315372) (lf 1946296333) (lf 1946296333)) (lf 105564995961004) (lf 9076798001593970114710) (lf 3342691)) (node (node (lf 792713258540826760) (lf 116561118134336) (lf 792713258540826760) (lf 792713258540826760)) (lf 1405154423445291032) (lf 15369543845) (lf 6641602564839673528336)) (node (node (lf 118208171532423) (lf 1163278) (lf 118208171532423) (lf 118208171532423)) (lf 11806208975238779568176) (lf 7852564565) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 130853024677926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1071978771065159878) (lf 3522847)) (node (node (lf 774704907479523460) (lf 6715425586424339398702) (lf 774704907479523460) (lf 774704907479523460)) (lf 64325255864371) (lf 1826911) (lf 3375485)) (node (node (lf 46731190542357) (lf 78074452492296) (lf 46731190542357) (lf 46731190542357)) (lf 1564861) (lf 16577781927) (lf 100065222246416)) (node (node (lf 101715094446217) (lf 1212436) (lf 101715094446217) (lf 101715094446217)) (lf 125357748953220) (lf 16577880279) (lf 116558702215196))) (node (node (node (lf 11208417415) (lf 109963242962996) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 8560226106682844512324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5839167571) (lf 3424567)) (node (node (lf 11745239183) (lf 9371900848231422787630) (lf 11745239183) (lf 11745239183)) (lf 103915996881045) (lf 1843297) (lf 6346364587667236257808)) (node (node (lf 117110136316053) (lf 9002803816279254106120) (lf 117110136316053) (lf 117110136316053)) (lf 499757) (lf 16040943819) (lf 86871619387416)) (node (node (lf 120958896808084) (lf 114359276273686) (lf 120958896808084) (lf 120958896808084)) (lf 40136939708425) (lf 16577798329) (lf 98966515908636))) (node (node (node (lf 7379382255801213173892) (lf 1736788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8781505959783715651750) (lf 990909030104334484) (lf 3457357)) (node (node (lf 26939175837705) (lf 7822284278442500816950) (lf 26939175837705) (lf 26939175837705)) (lf 101717107957911) (lf 1990891) (lf 6715326490739862650896)) (node (node (lf 47830836371463) (lf 7305703363693911605260) (lf 47830836371463) (lf 47830836371463)) (lf 8523341879) (lf 140203773485231) (lf 6641611576436974796824)) (node (node (lf 99517413499013) (lf 129754184122416) (lf 99517413499013) (lf 99517413499013)) (lf 1044949476249747652) (lf 2089153) (lf 94568603549726)))) (node (node (node (node (lf 1409392645) (lf 9371756724247253647390) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783114616842) (lf 2015350) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 14027415751) (lf 3211543)) (node (node (lf 3020136461) (lf 7896071249239915102252) (lf 3020136461) (lf 3020136461)) (lf 105564995944592) (lf 190221820510282) (lf 3211631)) (node (node (lf 936845489248256136) (lf 139650862661696) (lf 936845489248256136) (lf 936845489248256136)) (lf 106115288719513) (lf 7047274567) (lf 94567664025616)) (node (node (lf 7895918115861830975622) (lf 8707655914397899292686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1441187619047669808) (lf 16443662517) (lf 86871887822876))) (node (node (node (lf 1543626759) (lf 98967589650476) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 8707755012281399296048) (lf 97318390292621) (lf 97318390292621)) (lf 1071978771065127054) (lf 3227943)) (node (node (lf 25840603766799) (lf 7822239238048180518958) (lf 25840603766799) (lf 25840603766799)) (lf 31339638464533) (lf 8523604055) (lf 3473789)) (node (node (lf 83418980840614172431630340) (lf 82472499068936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1564843) (lf 1621353597059760200) (lf 9371810759746200797200)) (node (node (lf 828746454143238280) (lf 7674674278363839266836) (lf 828746454143238280) (lf 828746454143238280)) (lf 1468229559387750471) (lf 17114783927) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 135253084520516) (lf 26941189316623) (lf 26941189316623)) (lf 16309215443) (lf 3506491)) (node (node (lf 96217938911367) (lf 100067638165556) (lf 96217938911367) (lf 96217938911367)) (lf 9002839869819446395028) (lf 193520556818512) (lf 7822104113566684741648)) (node (node (lf 6641530511650192507012) (lf 127552476479496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953559197) (lf 893035) (lf 86871619387416)) (node (node (lf 1288063580368977934) (lf 114360215797796) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 57729796874309) (lf 1908921) (lf 9371765730346996776988))) (node (node (node (lf 900803498022609028) (lf 1835104) (lf 900803498022609028) (lf 900803498022609028)) (lf 8781505959233624260750) (lf 1761367) (lf 3490135)) (node (node (lf 10035389090457605750796) (lf 109963377180726) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 135801968320663) (lf 7047258149) (lf 9371657637358869921808)) (node (node (lf 100615582834835) (lf 8707691942095406694412) (lf 100615582834835) (lf 100615582834835)) (lf 12953575607) (lf 16040911023) (lf 7822203197156533583896)) (node (node (lf 125355869642884) (lf 114361557975096) (lf 125355869642884) (lf 125355869642884)) (lf 1044949476249731208) (lf 3260675) (lf 105563719991326))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1294366) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164140550) (lf 127556503011396) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1663115) (lf 3547567)) (node (node (lf 13624270987) (lf 9371729710346070769708) (lf 13624270987) (lf 13624270987)) (lf 35737416605713) (lf 135804116164759) (lf 3408225)) (node (node (lf 97316511015049) (lf 8265105215404137693238) (lf 97316511015049) (lf 97316511015049)) (lf 9076653869361651826838) (lf 15638241477) (lf 109960827043856)) (node (node (lf 100615582834823) (lf 8707800028486463782924) (lf 100615582834823) (lf 100615582834823)) (lf 12819292319) (lf 16443662547) (lf 7084369463003828371480))) (node (node (node (lf 11074084997) (lf 7896071241543333707806) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 8707755005684329529380) (lf 15772016811) (lf 15772016811)) (lf 14027382927) (lf 3490077)) (node (node (lf 95117487743109) (lf 109962706092076) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 1827019) (lf 3211639)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (lf 12416622745) (lf 16040927463) (lf 7084360451406527102992)) (node (node (lf 1253401) (lf 134149948997646) (lf 1253401) (lf 1253401)) (lf 1613893) (lf 1103514964915290292) (lf 9371657643955939688476))) (node (node (node (lf 9597689991) (lf 98967723868206) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 127555160834096) (lf 130304007577741) (lf 130304007577741)) (lf 6510223377) (lf 3457325)) (node (node (lf 96216999387275) (lf 7896071250339426730030) (lf 96216999387275) (lf 96216999387275)) (lf 93091568025198314593337364) (lf 15101321375) (lf 3408255)) (node (node (lf 117108525670547) (lf 107761266884616) (lf 117108525670547) (lf 117108525670547)) (lf 4362575917) (lf 15638241481) (lf 6346382606463792283672)) (node (node (lf 156134677913620) (lf 114359276273686) (lf 156134677913620) (lf 156134677913620)) (lf 118210990497927) (lf 140204310323383) (lf 94568469331996))) (node (node (node (lf 110510650499207) (lf 116561118134336) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403519221931) (lf 127557308317776) (lf 131403519221931) (lf 131403519221931)) (lf 64327135043605) (lf 3440961)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 31339772698647) (lf 942183) (lf 7084252365015470014480)) (node (node (lf 7822230220957885309060) (lf 81373255860236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564735) (lf 130307833233580) (lf 1245208)) (node (node (lf 122056462221454) (lf 129753513033766) (lf 122056462221454) (lf 122056462221454)) (lf 128106595147973) (lf 2089087) (lf 109961632350236)))) (node (node (node (node (lf 1138823) (lf 9371720695450234617886) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 1622086) (lf 100067236438150) (lf 100067236438150)) (lf 7315529797) (lf 3244303)) (node (node (lf 1946263563) (lf 9371756731943835041836) (lf 1946263563) (lf 1946263563)) (lf 106114751783057) (lf 1108007568553951382) (lf 3539297)) (node (node (lf 114908697043081) (lf 7896107289032050409536) (lf 114908697043081) (lf 114908697043081)) (lf 31339772813337) (lf 15906676901) (lf 1179664)) (node (node (lf 118208171532435) (lf 96766553096206) (lf 118208171532435) (lf 118208171532435)) (lf 17114325151) (lf 2007157) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 116558836432926) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 107763280150566) (lf 59926672416805) (lf 59926672416805)) (lf 16040681615) (lf 3440927)) (node (node (lf 774698310208405636) (lf 117659287601196) (lf 774698310208405636) (lf 774698310208405636)) (lf 16308920467) (lf 15101304989) (lf 3449251)) (node (node (lf 945853788350218387) (lf 76974940848136) (lf 945853788350218387) (lf 945853788350218387)) (lf 516147) (lf 16040911047) (lf 7084369458605781860368)) (node (node (lf 31337759285257) (lf 107762072190996) (lf 31337759285257) (lf 31337759285257)) (lf 125907571875973) (lf 13798700558169410289718) (lf 100066027552796))) (node (node (node (lf 10134610055) (lf 1425454) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 8707800052675719594040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101206673) (lf 3277107)) (node (node (lf 9731956871) (lf 109962840309806) (lf 9731956871) (lf 9731956871)) (lf 103916265447589) (lf 2089183) (lf 3539327)) (node (node (lf 117108525703317) (lf 127552476479496) (lf 117108525703317) (lf 117108525703317)) (lf 4094074909) (lf 16040960235) (lf 7895909108658213191704)) (node (node (lf 121506572181645) (lf 91269531746326) (lf 121506572181645) (lf 121506572181645)) (lf 1646665) (lf 16577896633) (lf 95667980976156))) (node (node (node (lf 110511187370117) (lf 116561655005256) (lf 110511187370117) (lf 110511187370117)) (lf 131403384938639) (lf 12544308434414017740820) (lf 3162439)) (node (node (lf 26939175854089) (lf 117659824472116) (lf 26939175854089) (lf 26939175854089)) (lf 65424633159703) (lf 1990885) (lf 86871082516496)) (node (node (lf 47832447000599) (lf 114358605185036) (lf 47832447000599) (lf 47832447000599)) (lf 8523358271) (lf 1957999) (lf 7895981166252251250712)) (node (node (lf 1351717) (lf 114361021104176) (lf 1351717) (lf 1351717)) (lf 114912455598217) (lf 17114783983) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 95668115193886) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1900648) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1495239061718728716) (lf 3457297)) (node (node (lf 3020038157) (lf 100067101294636) (lf 3020038157) (lf 3020038157)) (lf 97318457409680) (lf 778323) (lf 3178857)) (node (node (lf 936828446616682632) (lf 9371900858127027437632) (lf 936828446616682632) (lf 936828446616682632)) (lf 106115288719541) (lf 9003074085041038983332) (lf 6715389541134645952528)) (node (node (lf 118209782210711) (lf 90169483231246) (lf 118209782210711) (lf 118209782210711)) (lf 11806208975238779568176) (lf 7852564533) (lf 8265105198911463276568))) (node (node (node (lf 7231862348606289805445) (lf 9371909846634584522782) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 7674674293757002055728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 999913480043151502) (lf 3178789)) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (lf 29140480991253) (lf 6510338135) (lf 3391869)) (node (node (lf 46732801155093) (lf 6493893499862860808200) (lf 46732801155093) (lf 46732801155093)) (lf 1548467) (lf 15503777959) (lf 9371765723749927010320)) (node (node (lf 828746454143238280) (lf 127553281785876) (lf 828746454143238280) (lf 828746454143238280)) (lf 1026937276696404100) (lf 16577880247) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 127556503011396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430150867) (lf 3211577)) (node (node (lf 96217938911371) (lf 117659421818926) (lf 96217938911371) (lf 96217938911371)) (lf 6936804533563976614036) (lf 193520556818512) (lf 6641512492847125954576)) (node (node (lf 99516339626117) (lf 107761266884616) (lf 99516339626117) (lf 99516339626117)) (lf 499741) (lf 16040943787) (lf 6420178589958019465240)) (node (node (lf 120958896808076) (lf 129752439291926) (lf 120958896808076) (lf 120958896808076)) (lf 57729796874311) (lf 2007273) (lf 7084369465202851627036))) (node (node (node (lf 900799099506311300) (lf 139652204838996) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781442908838841073806) (lf 1098999269653364884) (lf 3490125)) (node (node (lf 44531361882121) (lf 7896071254737473241142) (lf 44531361882121) (lf 44531361882121)) (lf 105015777091735) (lf 133056612319460) (lf 7084261372214724771856)) (node (node (lf 47832447049751) (lf 7674638245168773726220) (lf 47832447049751) (lf 47832447049751)) (lf 4228243487) (lf 16040943791) (lf 6715398552731947221016)) (node (node (lf 125906229502117) (lf 130853695766576) (lf 125906229502117) (lf 125906229502117)) (lf 936859236700815496) (lf 1843393) (lf 95668115193886)))) (node (node (node (node (lf 2483134469) (lf 8264961087021922041886) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 7305703376888051138596) (lf 11745468587) (lf 11745468587)) (lf 16040730827) (lf 3375389)) (node (node (lf 86321394720907) (lf 105564659515436) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 1827037) (lf 3285391)) (node (node (lf 936845489248239752) (lf 116561655005256) (lf 936845489248239752) (lf 936845489248239752)) (lf 12953526455) (lf 7047274535) (lf 9371720687753653223440)) (node (node (lf 7896026205551489900690) (lf 101164599672846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1441187618913452080) (lf 134706483601589) (lf 6346391615862070296604))) (node (node (node (lf 2617368583) (lf 100067101294636) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 9002902917461288992816) (lf 103915728511141) (lf 103915728511141)) (lf 1071978770662473870) (lf 3309863)) (node (node (lf 25840603750411) (lf 7896026214343152943150) (lf 25840603750411) (lf 25840603750411)) (lf 64325255864357) (lf 6376054815) (lf 3506557)) (node (node (lf 86321931657363) (lf 82472499068936) (lf 86321931657363) (lf 86321931657363)) (lf 1466539) (lf 1621353597059760200) (lf 116557896908816)) (node (node (lf 101165338640520) (lf 108861583835156) (lf 101165338640520) (lf 101165338640520)) (lf 1468229558448218118) (lf 16577781975) (lf 6420241642551826022428))) (node (node (node (lf 40133852274697) (lf 123157516910646) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060943) (lf 114362497499206) (lf 61026184060943) (lf 61026184060943)) (lf 14430134419) (lf 3522875)) (node (node (lf 10671480967) (lf 9371765743541136310324) (lf 10671480967) (lf 10671480967)) (lf 9002857884217955877012) (lf 23623114832) (lf 83572547584016)) (node (node (lf 7822122132367603810436) (lf 129751499767816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685058221) (lf 7315742765) (lf 95667712540696)) (node (node (lf 1288081172555022350) (lf 1343524) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 44535120437257) (lf 135256306679992) (lf 7822284264148849655836))) (node (node (node (lf 1006739467) (lf 139653010145376) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 65426781003799) (lf 3359067)) (node (node (lf 10035389090457605750792) (lf 9371846809433940754486) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7010591510958326464662) (lf 7852630117) (lf 95667175669776)) (node (node (lf 118207768879251) (lf 107761535320076) (lf 118207768879251) (lf 118207768879251)) (lf 12953575599) (lf 17114718383) (lf 95667712540696)) (node (node (lf 125356406513796) (lf 1507384) (lf 125356406513796) (lf 125356406513796)) (lf 1663051) (lf 3293443) (lf 109961766567966))))) (node (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 129755526299716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5436432453) (lf 3178761)) (node (node (lf 909820592747806859) (lf 7084360466799689891884) (lf 909820592747806859) (lf 909820592747806859)) (lf 1369121227842879504) (lf 135804116066455) (lf 3473761)) (node (node (lf 114908697059465) (lf 117659958689846) (lf 114908697059465) (lf 114908697059465)) (lf 9076653868811560468630) (lf 15638241445) (lf 116557896908816)) (node (node (lf 118207768879239) (lf 127552744914956) (lf 118207768879239) (lf 118207768879239)) (lf 17114325175) (lf 16577880243) (lf 8264961083723387158552))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 96768163708966) (lf 1417261) (lf 1417261)) (lf 16040730767) (lf 3522845)) (node (node (lf 95118293082253) (lf 7896161321232462676012) (lf 95118293082253) (lf 95118293082253)) (lf 16308936883) (lf 1728715) (lf 3252619)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (lf 12953526425) (lf 15638257863) (lf 7822230214356251344912)) (node (node (lf 13745439023113) (lf 135249460641806) (lf 13745439023113) (lf 13745439023113)) (lf 5704851525) (lf 2023543) (lf 94568469331996))) (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7674728341350577111096) (lf 130303739076749) (lf 130303739076749)) (lf 53331750363153) (lf 3457327)) (node (node (lf 9731956875) (lf 105564793733166) (lf 9731956875) (lf 9731956875)) (lf 101716973740197) (lf 1827031) (lf 3441023)) (node (node (lf 117110136283283) (lf 108860778528776) (lf 117110136283283) (lf 117110136283283)) (lf 4362575901) (lf 128108541542600) (lf 6715317487938654404632)) (node (node (lf 156134677913612) (lf 1228822) (lf 156134677913612) (lf 156134677913612)) (lf 15503909063) (lf 140204310192311) (lf 9371720694350722990108))) (node (node (node (lf 110511187370119) (lf 123158187999296) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015240155303) (lf 129756331606096) (lf 105015240155303) (lf 105015240155303)) (lf 1531287650685304900) (lf 3506497)) (node (node (lf 9346855575561) (lf 9371810779537410097204) (lf 9346855575561) (lf 9346855575561)) (lf 65424767508519) (lf 1594336947366314084) (lf 7822122127965194256400)) (node (node (lf 1237015) (lf 82472767504396) (lf 1237015) (lf 1237015)) (lf 4362592311) (lf 15906717868) (lf 139648178307096)) (node (node (lf 122058542669974) (lf 101166881374256) (lf 122058542669974) (lf 122058542669974)) (lf 110514274869385) (lf 1720444884563640382) (lf 7896161312436369653788)))) (node (node (node (node (lf 1204359) (lf 6641611579735509680158) (lf 1204359) (lf 1204359)) (node (lf 126456052433063) (lf 127556637229126) (lf 126456052433063) (lf 126456052433063)) (lf 5436383245) (lf 3293455)) (node (node (lf 15944059559941) (lf 7084369473998944649260) (lf 15944059559941) (lf 15944059559941)) (lf 106114751766673) (lf 1108003719927611542) (lf 3195235)) (node (node (lf 114910844559501) (lf 109964048269376) (lf 114910844559501) (lf 114910844559501)) (lf 35737953558553) (lf 16443547845) (lf 139647641436176)) (node (node (lf 118209782145171) (lf 107761669537806) (lf 118209782145171) (lf 118209782145171)) (lf 9371810785588483047582) (lf 7852679253) (lf 9371810764144247308312))) (node (node (node (lf 11074183301) (lf 9371900839435329765406) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 108862791794726) (lf 59926672416781) (lf 59926672416781)) (lf 14966907023) (lf 3473695)) (node (node (lf 774704907479523466) (lf 9371909854331165917228) (lf 774704907479523466) (lf 774704907479523466)) (lf 1089971177462849682) (lf 14832803997) (lf 3187075)) (node (node (lf 1220629) (lf 6493884492663606050824) (lf 1220629) (lf 1220629)) (lf 516139) (lf 16040911015) (lf 7379517363785671557136)) (node (node (lf 84122774184073) (lf 108861583835156) (lf 84122774184073) (lf 84122774184073)) (lf 125358554284229) (lf 13798732086115580952630) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 139649654702126) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 108864805060676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709085524113) (lf 3309875)) (node (node (lf 96217938927759) (lf 7896161322331974303790) (lf 96217938927759) (lf 96217938927759)) (lf 101716973625493) (lf 1826975) (lf 5756068777307456864272)) (node (node (lf 99516071190661) (lf 134149546344456) (lf 99516071190661) (lf 99516071190661)) (lf 499765) (lf 15906726091) (lf 85772107743256)) (node (node (lf 103364630315148) (lf 107762206408726) (lf 103364630315148) (lf 103364630315148)) (lf 44535120453701) (lf 2023657) (lf 9371729701549977747484))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 131404458745999) (lf 134704470204565) (lf 3293511)) (node (node (lf 44531361898505) (lf 123157382692916) (lf 44531361898505) (lf 44531361898505)) (lf 93696104730989123407855654) (lf 1925351) (lf 6346391609265000529936)) (node (node (lf 30238650327059) (lf 1146892) (lf 30238650327059) (lf 30238650327059)) (lf 4228309039) (lf 1648378493627318318) (lf 94568200896536)) (node (node (lf 1315106069726666756) (lf 1441840) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 128106595131529) (lf 1148553160883421374) (lf 9371909845535072895004)))) (node (node (node (node (lf 872488965) (lf 9371729702649489375262) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1933420) (lf 1400875) (lf 1400875)) (lf 1495254455284219916) (lf 3522833)) (node (node (lf 24740957888517) (lf 9371765739143089799212) (lf 24740957888517) (lf 24740957888517)) (lf 864788446912544912) (lf 778315) (lf 3211625)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107974297) (lf 7449944167) (lf 7084324422609508073488)) (node (node (lf 118209782145159) (lf 91268994875406) (lf 118209782145159) (lf 118209782145159)) (lf 1441187619047702584) (lf 7852433461) (lf 117657945423896))) (node (node (node (lf 2617319431) (lf 139648580960286) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 107763951239216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1071971074081079438) (lf 3195173)) (node (node (lf 17043571204107) (lf 7084369475098456277038) (lf 17043571204107) (lf 17043571204107)) (lf 64324987412517) (lf 8523620447) (lf 3416479)) (node (node (lf 46731190509573) (lf 7674485120582419595272) (lf 46731190509573) (lf 46731190509573)) (lf 1548459) (lf 9076870068535266164902) (lf 7822284257551779889168)) (node (node (lf 84122707067016) (lf 134150351650836) (lf 84122707067016) (lf 84122707067016)) (lf 125358554259588) (lf 17114783975) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 1474612) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 129755526299716) (lf 1433647) (lf 1433647)) (lf 16309199059) (lf 3359035)) (node (node (lf 10671480971) (lf 9371909855430677545006) (lf 10671480971) (lf 10671480971)) (lf 9002857885867424759972) (lf 193520556818512) (lf 6715299469142098378768)) (node (node (lf 117108525670533) (lf 108860778528776) (lf 117108525670533) (lf 117108525670533)) (lf 12953559221) (lf 1071986469458493610) (lf 7084261376612771282968)) (node (node (lf 990895282651824268) (lf 130851950936086) (lf 990895282651824268) (lf 990895282651824268)) (lf 44535120453641) (lf 2007225) (lf 7822239228152575868956))) (node (node (node (lf 900803497552822404) (lf 1753174) (lf 900803497552822404) (lf 900803497552822404)) (lf 8781505959783715651726) (lf 1098995421161226388) (lf 3424597)) (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (lf 135801968418983) (lf 1876069) (lf 7822131135164449013776)) (node (node (lf 84023517546404981246148614) (lf 7231952416195958210572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8523341871) (lf 17114718439) (lf 7084333434206809341976)) (node (node (lf 125906229436549) (lf 107764488110136) (lf 125906229436549) (lf 125906229436549)) (lf 1044945627757707400) (lf 17047486656) (lf 98966650126366)))) (node (node (node (node (lf 2483200005) (lf 100066161770526) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 101166076067876) (lf 11611234443) (lf 11611234443)) (lf 14027415695) (lf 3391773)) (node (node (lf 95117487743115) (lf 9371810775139363586092) (lf 95117487743115) (lf 95117487743115)) (lf 3691421747) (lf 1810643) (lf 3342703)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 12416639129) (lf 7986864231) (lf 7822203192758487072784)) (node (node (lf 7896026202252887867526) (lf 107761669537806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953575601) (lf 16443547861) (lf 6715326497336932417564))) (node (node (node (lf 4764852231) (lf 105564659515436) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 114361021104176) (lf 97318390243469) (lf 97318390243469)) (lf 1712209) (lf 3326247)) (node (node (lf 25840603750407) (lf 100067235512366) (lf 25840603750407) (lf 25840603750407)) (lf 64325255864341) (lf 8523603999) (lf 3539325)) (node (node (lf 99516071190675) (lf 90169080578056) (lf 99516071190675) (lf 99516071190675)) (lf 104466222563498) (lf 197919140266056) (lf 9371900831738748370960)) (node (node (lf 101165338624136) (lf 9002947938064399990804) (lf 101165338624136) (lf 101165338624136)) (lf 14430052551) (lf 16577781943) (lf 6715389547731715719196))) (node (node (node (lf 9740205138888510980100) (lf 1490998) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049777679) (lf 127556637229126) (lf 61026049777679) (lf 61026049777679)) (lf 16309182611) (lf 3350935)) (node (node (lf 11745222791) (lf 7379562419573154644020) (lf 11745222791) (lf 11745222791)) (lf 9002857885867424645268) (lf 15101305041) (lf 9371630615761105649680)) (node (node (lf 7822230220957885309074) (lf 78074720927756) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685058205) (lf 893029) (lf 98966247473176)) (node (node (lf 1288081174635470870) (lf 107763280150566) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 57729259970569) (lf 25502318652) (lf 7896071240443822080028))) (node (node (node (lf 9597722763) (lf 2080894) (lf 9597722763) (lf 9597722763)) (lf 35737416622125) (lf 65426780905495) (lf 3391835)) (node (node (lf 10035389090457605734408) (lf 7896161326730020814902) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 9076653869361651925158) (lf 7852564517) (lf 98965710602256)) (node (node (lf 87421443301511) (lf 108861046964236) (lf 87421443301511) (lf 87421443301511)) (lf 12953575583) (lf 1144045712696983726) (lf 9371729699350954491928)) (node (node (lf 1026919682631049348) (lf 108864805060676) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 876619) (lf 3416479) (lf 116558836432926))))) (node (node (node (node (node (lf 1138821) (lf 6420241643651337650206) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 134153572876356) (lf 100617059360903) (lf 100617059360903)) (lf 5033730061) (lf 3211529)) (node (node (lf 1155085) (lf 7379508371979579588652) (lf 1155085) (lf 1155085)) (lf 106114751783085) (lf 1108007568553951430) (lf 3490145)) (node (node (lf 114910844559503) (lf 139650191573046) (lf 114910844559503) (lf 114910844559503)) (lf 1515577) (lf 16443613413) (lf 117657408552976)) (node (node (lf 118209782161559) (lf 129751768203276) (lf 118209782161559) (lf 118209782161559)) (lf 12819226783) (lf 16309182643) (lf 9371765728147973521432))) (node (node (node (lf 10000375941) (lf 109961766567966) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 9002803832771928522790) (lf 59926672416811) (lf 59926672416811)) (lf 16040681671) (lf 3359007)) (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (lf 12282388627) (lf 122060556353738) (lf 3309943)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 864792845495992472) (lf 15638257831) (lf 98965710602256)) (node (node (lf 31337759301653) (lf 90169885884436) (lf 31337759301653) (lf 31337759301653)) (lf 125908377215173) (lf 69826975031351) (lf 95667980976156))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 107764488110136) (lf 130304812884109) (lf 130304812884109)) (lf 15101206729) (lf 3211569)) (node (node (lf 87420906365063) (lf 9371810776238875213870) (lf 87420906365063) (lf 87420906365063)) (lf 101716973740181) (lf 17114587351) (lf 3473791)) (node (node (lf 86321931657349) (lf 114358336749576) (lf 86321931657349) (lf 86321931657349)) (lf 532541) (lf 7449976939) (lf 7084252369413516525592)) (node (node (lf 1279055281468375052) (lf 127553416003606) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 14430036103) (lf 9372058511608756486326) (lf 7084333436405832597532))) (node (node (node (lf 84122371432581) (lf 1572928) (lf 84122371432581) (lf 84122371432581)) (lf 131403519221927) (lf 1531270608053633044) (lf 3522881)) (node (node (lf 26939175854093) (lf 109963242962996) (lf 26939175854093) (lf 26939175854093)) (lf 65424767508503) (lf 1892581) (lf 85771570872336)) (node (node (lf 30238650343447) (lf 82472767504396) (lf 30238650343447) (lf 30238650343447)) (lf 4362592303) (lf 130307833233580) (lf 6715389545532692463640)) (node (node (lf 122058542669966) (lf 107763951239216) (lf 122058542669966) (lf 122058542669966)) (lf 114912455614601) (lf 1720444884563509310) (lf 116558702215196)))) (node (node (node (node (lf 1204363) (lf 7822203200455068467230) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 1704016) (lf 126455515504774) (lf 126455515504774)) (lf 7315529741) (lf 3326223)) (node (node (lf 24740957921293) (lf 7822239236948668891180) (lf 24740957921293) (lf 24740957921293)) (lf 864788446912544912) (lf 1108007568553853078) (lf 3309923)) (node (node (lf 114910844559497) (lf 7896161332227578953792) (lf 114910844559497) (lf 114910844559497)) (lf 35737953542169) (lf 16443547813) (lf 6420241635954756255760)) (node (node (lf 100615985488007) (lf 114358739402766) (lf 100615985488007) (lf 100615985488007)) (lf 1581121) (lf 7852679221) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 8265105202209998159902) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 114360350015526) (lf 59926403915789) (lf 59926403915789)) (lf 16040648847) (lf 3490079)) (node (node (lf 774704907278172292) (lf 139649520484396) (lf 774704907278172292) (lf 774704907278172292)) (lf 1482805) (lf 123160135106716) (lf 3219847)) (node (node (lf 29139004497941) (lf 7674476113383164837896) (lf 29139004497941) (lf 29139004497941)) (lf 1414164371881738282) (lf 16577781959) (lf 7822239221555506102288)) (node (node (lf 101715094462601) (lf 114359142055956) (lf 101715094462601) (lf 101715094462601)) (lf 116561655931012) (lf 17114783987) (lf 109961632350236))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 114362363281476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123159329702032) (lf 3424565)) (node (node (lf 10671497359) (lf 116559910174766) (lf 10671497359) (lf 10671497359)) (lf 134702591025317) (lf 17114587295) (lf 83572547584016)) (node (node (lf 117108257235077) (lf 7674638242969750470664) (lf 117108257235077) (lf 117108257235077)) (lf 4094009373) (lf 15906726059) (lf 9371648634557661675544)) (node (node (lf 120956816359564) (lf 108861718052886) (lf 120956816359564) (lf 120956816359564)) (lf 57729259987013) (lf 2023609) (lf 7084360458003596869660))) (node (node (node (lf 684626317392527492) (lf 1638472) (lf 684626317392527492) (lf 684626317392527492)) (lf 7010555477762724118670) (lf 1098999269653364932) (lf 3391821)) (node (node (lf 44533509398543) (lf 139650057355316) (lf 44533509398543) (lf 44533509398543)) (lf 93696104730989123407855638) (lf 1990887) (lf 6420178585559972954128)) (node (node (lf 47830836371475) (lf 7305649320498383061004) (lf 47830836371475) (lf 47830836371475)) (lf 4228309023) (lf 17114718443) (lf 9371720692151699734552)) (node (node (lf 1315106070263537668) (lf 127555160834096) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 128107132035209) (lf 2089185) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 1998964) (lf 3154485291) (lf 3154485291)) (lf 1495254455284170764) (lf 3277077)) (node (node (lf 1946263557) (lf 7822284272944942678060) (lf 1946263557) (lf 1946263557)) (lf 105564995960976) (lf 680011) (lf 3342697)) (node (node (lf 936845489248256140) (lf 9371909865326282195008) (lf 936845489248256140) (lf 936845489248256140)) (lf 12416639157) (lf 7986815079) (lf 7822194185559232315408)) (node (node (lf 6715326495144419672198) (lf 7674638246268285353998) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1441187619047702576) (lf 16443662549) (lf 139648178307096))) (node (node (node (lf 4764803079) (lf 95669054717996) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292645) (lf 9002893910262034235440) (lf 97318390292645) (lf 97318390292645)) (lf 1071978771065159822) (lf 3162407)) (node (node (lf 17043571204103) (lf 7379517380278345973806) (lf 17043571204103) (lf 17043571204103)) (lf 64324987412501) (lf 6510338079) (lf 3441021)) (node (node (lf 46732801187861) (lf 81372987424776) (lf 46732801187861) (lf 46732801187861)) (lf 1564851) (lf 1908841) (lf 105562780467216)) (node (node (lf 101165338640532) (lf 90169885884436) (lf 101165338640532) (lf 101165338640532)) (lf 1630279) (lf 17114783959) (lf 1277980))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 134153572876356) (lf 26941189349391) (lf 26941189349391)) (lf 14295916691) (lf 3391803)) (node (node (lf 11745222795) (lf 139649654702126) (lf 11745222795) (lf 11745222795)) (lf 9002857885867424759956) (lf 23623114846) (lf 7084234350616960499728)) (node (node (lf 117110136348821) (lf 114358336749576) (lf 117110136348821) (lf 117110136348821)) (lf 12953559213) (lf 1941613) (lf 8264852997332330070040)) (node (node (lf 1302559) (lf 108862657576996) (lf 1302559) (lf 1302559)) (lf 57729259986953) (lf 16443580601) (lf 7896026204447548293148))) (node (node (node (lf 900803498022609030) (lf 139652339056726) (lf 900803498022609030) (lf 900803498022609030)) (lf 8781505959783715618958) (lf 1098999269653250196) (lf 3424599)) (node (node (lf 44533509398537) (lf 9371810780636921724982) (lf 44533509398537) (lf 44533509398537)) (lf 135801968418967) (lf 7047258181) (lf 86871082516496)) (node (node (lf 87421443301523) (lf 7674674273965792755724) (lf 87421443301523) (lf 87421443301523)) (lf 8523341855) (lf 140203773452463) (lf 7379481339386699038744)) (node (node (lf 125356406571173) (lf 108863999754296) (lf 125356406571173) (lf 125356406571173)) (lf 1044949476249747592) (lf 3227907) (lf 100066161770526)))) (node (node (node (node (lf 9463472261) (lf 9371765731446508404766) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 107763145932836) (lf 15772000427) (lf 15772000427)) (lf 14966988999) (lf 3440925)) (node (node (lf 95118293049483) (lf 7822320301741961707564) (lf 95118293049483) (lf 95118293049483)) (lf 11289920813158069854226) (lf 1810635) (lf 3482023)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 106115288703129) (lf 7986798631) (lf 95667175669776)) (node (node (lf 7896026205551489900678) (lf 108861181181966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953526449) (lf 16443547829) (lf 7822131141761518780444))) (node (node (node (lf 2617434119) (lf 116559775957036) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577765) (lf 8707800048277673082928) (lf 130304007577765) (lf 130304007577765)) (lf 6510223433) (lf 3309867)) (node (node (lf 9961448974183116652550) (lf 9371765740242601426990) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 64324987297813) (lf 15101321431) (lf 3359103)) (node (node (lf 117108257235091) (lf 91268592222216) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 197919140249672) (lf 139647641436176)) (node (node (lf 1286173) (lf 90170020102166) (lf 1286173) (lf 1286173)) (lf 15503794375) (lf 16577650871) (lf 7084324429206577840156))) (node (node (node (lf 9740205143286557491204) (lf 139650191573046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91276186993368266130636814) (lf 129755660517446) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1089988771796639890) (lf 3375425)) (node (node (lf 11745353871) (lf 7822284277342989189172) (lf 11745353871) (lf 11745353871)) (lf 1499191) (lf 123709958095056) (lf 6346382602065745772560)) (node (node (lf 7822230218758660702340) (lf 6493893502061884063756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12684992669) (lf 892973) (lf 105563317338136)) (node (node (lf 1288081174635470862) (lf 114360350015526) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 57729796874249) (lf 25502253116) (lf 105563585773596))) (node (node (node (lf 13624254603) (lf 7822203208151649861676) (lf 13624254603) (lf 13624254603)) (lf 26941189365777) (lf 12618104422856248672278) (lf 3318163)) (node (node (lf 79724190736521) (lf 116560447045686) (lf 79724190736521) (lf 79724190736521)) (lf 9076653869361651925142) (lf 15906709733) (lf 100065222246416)) (node (node (lf 100615985504407) (lf 8707754992490189996044) (lf 100615985504407) (lf 100615985504407)) (lf 17114341567) (lf 7986913395) (lf 7084360455804573614104)) (node (node (lf 1368103) (lf 114362363281476) (lf 1368103) (lf 1368103)) (lf 614411) (lf 3449251) (lf 117658348077086))))))
set_option maxRecDepth 524288 in
private def p19954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec234fc4a1094a10ca34dc09b00211a46255835d03a518e625581ce840302fc31c82008c0b2c4c29082590c091a3e57f84c10a75099e13386898a5a083a343c4cd0716079a30bc617000519fe29983c88cfb2bfc2608b748cf7146c564467386a22d02338c5230a8919a61848a8c8c4b19a431246158cd21852337c6890d0d197634486728c1f197430745fb8cfe17ea336c67f0cd9183633f860c8cb31a7c33846138d3e184a327c6ab0c9d192e35a864a8c931ad432446578d6a19ba24cc6c1093117e634d85f88c7f1abc31f44e58d221392326c68f09c9126633d84988c9719f424c432f8cb20cba324c657065d0a7e326829e8c7f192414f45f98c960a7a10cc63f0431000e2fc80028bef17dc00145fb8bf6000a5bcc4ab163d2c4e0208b12954f0dec5534b4d8a4e2b9255bc3530bb90be602882f88d33132c34c469380aa2ada28cc33b06720bf21dcc5190d260ee2129c177002103060608010849b093419a82528a77127c21b45178a2e14ec5a64b7789362dd624f843296e714245924a9587022a52311c623065e1a2432c463d8cba18f25b8c54b14cd2dbe2638ae896db011c03a4ac9962e14ee31b853a85f30be45644b6b8a6208322c1c583094e049c22f4b6981ae00425abc51b16ad2d9e2a684a695df141c34bc54b0ac1182630486970a711a662bd8ae8885b10b425345478a8e1a362b684e50d321abc34646ad86d61a8e25a8aee887314742a385ab0d5a1a8a21ac435094610e232ac6c10caa0cba2b1c4ff0ac511de2df830088eb11d424e847696cb16fc2464b63895a073a5b0c4a50946121a5afc4a5090d2c9601583b08cd72c94598405f80be19aa5aec187037516be2d784f28d5b1abc34684e48d431ab43504b178a3e2c5a5adc61d0c5116b6111833c8b5310bc08c44e38b5a138c2d44b598a3e0bac1014b5784b20802302c66d16ae080202fc6ad0c0a017a120c24104720cf25abc67f0c752c06278857c8d2714ec5808692891f0f94584448d891a12842474b5588a6122a5a6c2eb16992d4e297830380920f22180c301066e0c0a352c01f01fe2cb231cc6390c171a943054b51801200140cb4b4f800a06625a6c51b007e080a16ec44b15fd0b6616e833305b12d2e53c81dc969313141de8486968f12a45a2c4bf09bd2ad602a8ab496870604264848a929b052c25684728357002c055419f93f606ac4d8419b833e00340cd493d926e253415f893c8ad30da425b81628acb12a426f44e98ad213a42b24b4181262bdc2af8233167f1ae4321c69f0c85020e21c8431010603820fec51103f92cf61988b3b8986079a59cc0d500212cde1c082fa966b04840cc4b3389ce13a42be46978cba1a5a598c07d01c12cbe26284a6965b01f405546b3853a0cbc35986b09653126c5944b2b8982137c594c49f08612c9e25483b4964b13340f2465b865e19a432d4b2385de1b14328c6ab0ca12c861258253043a02a255cc38715712c7e26184de963b01f4054445588aa162258dc21d00212c662f5857c962f0b941014b1586f60e82589c52107752c46150833c961f13042194b0d8a5a18d6023820e8c0f017431a86af0c0d18de31b869288cb1194585c6b70ceb1aac33a4b09804a0eca359c6c10ca90e4e1b383928bfb1acc2fe8b078d06135a582c34507292c0e28b83b896031ab43354aff8982137a2c1c583094d007615c84f9003a07ba040c21b0102038257ecafd01ea039c4c74afd92ba03bc4b540b18242056a056c0ad000e02c257dc44301f12a261c18a8882c7058c26b4af986de059c0ee4ad986ce2b6257bc3510abe177a57ac34709662bce26c8163872e057634386890cc901e60ae800902c501de03c800500ed2bc601783ae80ff01fc0554aef89b22bb62f48aeb8d7e1a02553c287154d2ba61c485ec95cf140c1d64ae58a0a1512571c533041d2b86293820e95bf0aa419e4add8a4a0f2256dc2a105f92b661a3839695af18c43294ad58a120eb2569c5090769107e20c841f0902129a568c51100620ec2318c6af0c69048e091833c84cb0994130833c8c0718c426c86030d152b3e10885270a660fd255fc00f0341189e55f8626959b15ac13a4acb8d021362564c53104212b1e0928196958b04840cb4ac3895629c2560c35f07352afe3608680957b05540a18010957704fc0a78010873712b41cd4ab9899a037c0f34ab78a66084a30bc69b0c2d2ad629982108cf3187434146418d6a190233bc6890cf117fe2ff867695670d640e945638a96158a558c64f0d561ada557c21b04e12ab630086ba9557021c2ab8aa095531afc3584aa786ae0e82552c31f14e92a8e19d82789543086c1274a8d86ca2a3254fca9107292a76330861d8d6a187254dca9107252a66228847e952f04b42c58472952b0a84549c21b06b60cf2548ca7f0cc12a3e1ae814903a12a3614e82ee951705440de4a8982fe0792543c50d07652a1631986378d5a18da363c6cb0726199e30186668c8b1b1c34f8644950704840084a8188a611ca53fc6b50d6529f632f8a7b8d82189a53cc6c90c5f1a2431746bf8d821afa53bc087049d29d61aa83a094e71afc360865e94e30d7c0e94a6f86ce0d1413e8397011e19940e286018c02188a536c0f90c23187435a86108737052c0e8439987360ca41cc4a6b868a070a534c4b706d20772533c4010861) (ReplayFast.packedGroup 6 0xeb20abc4ad02ad32962598a9899470a0462d43bb806e0eea610c385184130ee22d8c3a9863114c6184ab186962ac25c9c0551725314e1a78c52992b12f464a4bc986e22f22370c0490dc130461a88c1097870d7c5e14bcb895a2f2a650c37d1675327e1ac839a83d313340f4446d8a1a11b25ccc03117312d5e1f68b568cff015433f41fd806207f264dc37714f61afc64d4c9d86fa311264dc4bd192a07742d28165091532661ca8a9d18a52dce5688b730491325e0e881d300fa2af20aac15503a932561bb85e697bf0d4c30e8a7f03862f7c55b4c93826232461a981c2979312e45e44c8f897a29ec35f81dd05ce179a0f4c38701be07a2646c4b509ad055e0ab85a108e52fce1af8bf29917029460c4c8982ce29a2643c5b905fd321625984d6827301ec00c8138990712ec0b481dc9903033c0894c7f899a31f606781e698f7135c575caeb0bcd31e60bf838305f52f361ad8bcd05a931de2b784f298eb0d4c0e24c73812207122d7c5b50b5d1ad61c586b48dc30f9c634446d805e11b2369cc730da604c43704c73826e04cc36643e187c21aaa638c3170646066a637c3c107e531b6068811298d70fc403945cb8b96122a542c4ff176907b654281ec87770f441dd4c6982162c4a303c60703d9319e25e81de95c70d4c2ef464794fa0e5227cc05515c510b63308390802b0f7c27c8014850b10b432382848c2f13fc33841398c2e04e2632c51b0075318618e818718c1318e27f869698c316fc17f4c5f89fe2dfc2a24c5d8e3e1cdc62dc27d0e313166224811a8acf13b42b346478c62191a62bc4b7186531561b4839498a702640e24c518a12141c2374c4f953e177a331c6510cc531362a884a68323062c0c8801098970e0c264819303c9245e25984b5122d31261c1817f03c1311e264818103c53116264818103c9310e047867909ad3106047867909b130fe07c86158c2a1a2a61ec4a50946122a619c1df0b47189c26b44f18d7e29ec1bb8c1f03be15ac059843a811f0d3c04781c4892f02cc08b446988a211a2233c34304fa30ca202c4f10b4509de24b840508cd09ce13b833904e530ee262817b091530e60a58b6298330d7460c4c378b6e1a6261acbd515ed30ce10b8232984317146104c31829611c2617c185037530b62558a8e985729cc2f34c29842e09fc3394c2788b604aa612c02100e5308e026820a980f2ad421a46b7980e1ada610c18705fd307e1bb84bd0bd13076201808498370dec14583a0983305240e64bdf825a2f7a609c37b1825305e1a78bc70b2a189435e8c10960313bc5804c1589560b72566c0b31599304e1458aa49823157c2f04c0f853a30362ca82c298171984604ca7f15ed301e33a846897f7100c5fd4c05840e2cda601c36b0bcd2e361bc8b8c98030d342ca85dc88ff197423f4be786be02940e6813b028e2f0c24f806100222c6c5f3810301092ff60518bfc97ff086c14480d10af60e2413a4bfd813a00425fdc0c501092fe615082d697ef16940b2830097eb2a442ef4bf389562b0c0e88027013e04ec00842c3869a0b0c2ee4bf18ca218aa5f7c50d07610836296820c97d70d7c5f54bed88ae04aa5f5c4ab17852fa619283a097cf02940e68be7049d2f965f2824897cf09240a38be58a1607ea5f1c3530aae177a5f0c45309112f7e2c582d697bb02940e64bdb893a0b725ecc15105ad2f5e25482dc9773117c5dc4bbf89d62efa5eac6bb17a719bc2694bd180a62b125e7c4c3151119de1c38676956304bc0e142c395620b0a5e6c33b04952f2e0ab81d09793169c2f342b5856a08d25e3c34901322f1609b81c68cef033459d465d8cee1b2232cc65d0d75105635c865908292f0e05281d2978300bc3554bbf89e215825dec379062629d25ddc1650b4a0bfa57dc4ab03a518b604980b904fe077c57d86130c592a361f48a8c840307bc15d82009773009c0b081cb094d2a0e0258a8284d701341354bb7805207e20fbc50f03ed14461ce833c80bb144402e4bb38992079a304c20f152a084228ac02b075d10b627c8bb28767144401883b480bb00c41d94015802a1454079860900b910a6214842c83df0aec0f744fd8d7a17820f7c4fd03dd2ed6292854495af0a8417f420195ae0c4201dc03b04012ece00d822903d9080603d80e704012ec6150838105fd2ebe24d848a95430d6c5504bad82f604aa5d5c50503f12cbe2298b2e9753128426f4ba7808a01ba5d2c1ad00dd2e8e0228072974314440fd4b9f86ae0e845cec339049d2e6e01283eb00e52e6628881f8972f0c1c0db4b95808601ba27bc51b09ed2e4e29980d1041d1a2609080c1166909ae1358688972300440c480e0971f0e0c17f4b8d86320e82325c4d70c961a0a5c5c2a105a52e26298820e970f0aa422a4b85844613ca5c1c4a1094a10da5c0c12b002111b623683b496ff13b42b04b7d89522bfa5bdc38506790e7e1cf82968a7312a423844f789ee14e25bac4d10be914fe29f80be96af00942fb420184b208025a0c37d03c12326151812a916f22dc0b988c89627007c039460b854e04aa2fbc503076114fe30585f68a7b128c26f44e18a7e138429e4ac98986078a546c04915b91b0629184348d6b133c0f446af899a078a31dc5fb0c7518de27f854489ef18dc27b453980762d5a27bc4f70a71181629583c8807b00f430246ab8a12)) (q (ReplayFast.packedGroup 6 0x70c55b812d1b6937066d28aad180136fe1a986c30d9632ee6d48cba97d30df45f44dbd803e02a26ddc4e70af936e60b58b229b6f0a9c17f46698b4e19a269cca7b0d7e319c60f80b30ad609e2159c3851a7108c615982309b6b162c5404da986a636a2591c3710b4e2c8c5e4451986d20e5a285c50b1b6507ee28281fa84c3098428c4db3804607ea6d8ca7b0d7e2eec19d8acc9b5f086c55586c30c522b3268dc5bf030e346a6d6c505049936ae2628b549b53187453f81c3057a2ada671c52719c5369e15f8ab69b4b0d2c09b81c2981b04dc6064cb386ca0e52555c3530c3a29fc5554acd86ee2b325f8c36f19652aae63a8aab0bbd2e8630e81c28c9f00c45d042c18c3e193c16042ef82e612ec1778bf103b9368e2ce84f289fb0d4c27e8c749b430f9c2444cc78ae2331a6cfc43b077a113a0adc00502b500b616b802d05a9367600580050155323e1b88c8f0c35366e25e837703b936661bb8c8e98cf0ddc6334bb786ba19620fcc1f900460b4a32cc149176e306220bc4170cb22bda3b0c76110c906ae00f81ab00e50e461b283909b2f141428082d89b2b0ef45b5c4c516d520be0b58167105d364e2b580b304e5301e603827283eb054c0fa82d89b2301441394d8f844230726c6c401165d07e61698d8903f10ba6150859f0b3232ba10ac6bf042a15ac60f421586de29ec35f8c6705d202cc32a821504e907a60c781890021037e06f81e9125b03cc028826e85d30dc425e8c9505d20772108c02700520b62079c21104e903b649680f301ca03b44b94d8b86860e5a0c9c383032511fe25c85a7179211440b5847e976f36245db82d2977712f41bb8a7b0d7e2eea6c4c2d30a1e0b5a4f8c4e913e112462d284909a6b133469a4cb7854232da6c3c36b072d361602581969b072a441cb4d8186fa079a59fc35118222cfc1194d7f899a2a2227ec62509f9358e6b18b8905fd35f617086549af72a741ca46118c2203f26bccb31000a2c726bbc17d0d5d35d6021804704dd08462bc821104dd30160c18c04999f333c4324d73876a0ecc01582489ae30d6c0f88d4c9adf128c6b6c09f010935ae1a98c729ad32ce43574d6788b216c42cc8cf09acb173c6644b4b86ee12f45a58c1e94f30ddc53c4d6385420bea6b0c1e50096079a6afc35b02a6029c0e649f380de24cc01081cc932f1ac435f8bc892bf09744f94933803e01ba079c93312be03cc4cb494f8936127c21d492d926624b4074894e9abb01140cb4d5b81022cc41274431877a13142184071803e01c2675c4c519d535663618bc8974f2d445d34d5788be129a6aac4bb06ee2f240b98b4a85930b2419e4d53825a06e2676c4cd03ca33b40f34d5186b607c40a982d29a9f0a842dc82fc9a9b007c1244a79843609bc55780b30ad629e46334bcd83e62f32296c27504de14b46a5c047042129e653c8c1e9a9316942b585e4832716fc0c982fe9a8f059c1774d41841a35026a2c4bd15f1350e20785de82af114c0ab4b6b8d3e1222349cb6b0d26082c028848c9a831a4c61184349a7f0d941868394833b34f40ce47618ec20c3442d4d3d854604841694d3b868e177269cc5c50bd934de2d28c949a6b0cdc1518b3903cd34ce2d0815105b132b61ad8cad05a533b60bb8b388447088c6764ceb99d612222aac4010ade1552698c3bd07e534be67e8c728a631a64674853104e134b619c82509a570d146394d298086012c0da4d27877a10d2692cab50919348e0c283c309192eee64a8bbb03b9348633083969a270dac6894acd983e2b346334d1f830207a2522c411148934765568c7499df15ec6774d1b8602346627c8b649a2f087c19e4d1586b607cc2cf82d499b312f466c4d138d621af46478cba84a705f41294d11808601ca687ccfd038534360f9859f05b12ce606d8b38974706f45d181b69a17114c4a64d0986e6077a5b4c0dd16d12a4e1518a929a070d4c68181c281b3150c2cf85da81a703640694d0783e2053416c4d0583d60b4a681caad156d340659880051659133e2678a8899ff05040a9801099fb2a741cb4cfb94fa0e5a5cccb9908e933e653e81de99ef05a44e2481186ce0da44084cf5810e31d2679c52d0f27014410747578f2605cc3ab490386760cd416a40d381a6004240dc13d00211e163c2890302d2206a678c2a50b1133be1c48cc90436037c0f482f904f12dbe2db8b6e99db10042aa4cc1854600422e1c5c3198133ae252843099d309c4671827499cf00ac1fc4ce183a233840e94b85970a0cf2672c0291755338e026821099c3009c0554cdf83a607440138b2c865b0a0c1964afd95fa25a44f580e913153376079896899b708f416d4cd98172077a66bccad05b5335619e821f09e5334e3238af899a329f41c84ccf85022122666c0470415332e162833c9993133c1c585ec998f15dc2794cc5858a0942661c28115b133062e084f2992f12b464b42338abe08ca65fc5b90d3132f61b28a9e9977199c1ca4cb98976077a339c36903bd0cb61a38af70ce61af41968667072d32de1c1833c88cf190c2334cb582ca06da5e5c35d179532ce0b984bb03b932c60a88474995f13cc2d9820905f932b619d82508b7b0b2412845b38b6616f42794233812608ca5c7c2a1171d32ae262843699530ef4246462d86e618b25f3cc8b17cd313e1a38c4e89ef0f6427b4ca78a1a) (ReplayFast.packedGroup 6 0x7060968087038139c61ac83a09cdf0d147204e6d868e3902735c15d0729135626a8679156139a61c1817f15ad32c62d08cb08baf175c23a4e6787163112643c2a1070a321a732c3d112952a6e1a68a9b18012a465488c009cc701b40de4e61953a070a72fc3471a7d0bee150831306f20bea72ec67909b5353e3418a7f18012ece1c28d4e9473110c26c4a1b86fa2eca4b8ca39143608bc4b8469d863e1152307c69d0c1e02fa72dc49b03a139665008a0b07a22522313c4b706de189a72bc4ab15fd39561aa82a106262f7a729c36b072939461a98e4f8c3a29fc6a18c74955b2ab45714d1d9a3a2b8a673c01f19cd3936099812f0f611d7642987a902621d72303c037002e181a567cacf07022b82725c9ed01d72524075899097df11c45f784729b77152c6dd85609c93193c2d0805c953f0d4c54f8ae2974b094c095486b8a5613ca428c045174919ee435859510a10106020867a89cb041466542058afe0bac272863d0409391e014823d02022cb2722c5bb090d38060238e009c870d640e64e4186d212dc5794ce58cde135a171c4c306fa0792100c2e3040126e611e8ce4857f0afc4dc4d0f868e343a615c36b097230ac6c34e15896a38546014e3f825a11d271ec55f0e3138ee6f98c249c7312d4575415b801a056a71bc86f0ec6016c3854e3586f20c6c1d0416782ce0dbc66e4e3389522a02662c35b06763312628c007000a01ac6f54b6798a22d9c2b04b5b99222d6c0ee4db9853a36e2718c44715fd38be60085950d6d38b61a581c2809b01345704e1d9c3a10d26c7c37518f50e6633383989a9f0c5c6a7445d81ae363a155c2ab08b9088e2b9822289e312f4278468980961a225c8c04b172122d61b888b49af70d146bd4e2b819e04625e6c50117992bb625a8aed09ad28961b5836706ca22fa4afc95307b2256241bc83712be2892714c437080602ba713c34f038938960c38b64973305442d08b991a65388e25a84b7100934ce1918d329c43002c00280ae9af735ec0e2459b827a166a419c4b5096e12cc4194e1f817237e2641c3691905342630e8c75010e0d6c127833b17bd29de5ef8c75067629da582c3691609316e12d8c6692d32bdc38a492f81723422077c0ed01d6039c077892e9253131424440f781ee03d449444a18942316a4aec0530791189e31384d8926312dc30d861d14f61a0c0ef80ef09b124ae4b4892b126203c44ae4e1d99560f22018c031075d386e25a8af29c330d145794e1789ce0f2270acbd30d912bae57584d89c270a04141888296bf0cdc19882d4962b2d7c21d40ab801e0024055445586aa2c52152c2a508a938461ee8a4e99330d3c64c4e0f868a07126c3c3471b0d3836299867f1ace13ca705c6fb0e0627aa2cdc45b0b351f1e3e387bf05021eea3e3c28304fe1f1a704cc531c0f189435e8af6930708ac11489828e0710fc22187029c0b2b441d68af10a1a0b624a3c947075d25ae1b588068e371c6c390827d0e7100c6018896a98f712d463d494786ba054c01581cc9283251c4a04d5785460a946ab4e03868e31525d6c37319b9076e25b860303b5211e1b988468b370a8c5d6456789ce159a167c2cd059d11562cd845481c3001c00280e0802b00d400a4cd586b6335227bc9ed141e2784509899109ee2802522ca451495371e52d8a6307ae255a40dc021103601d22e0c3850b82371a495c0eb01ce24aa700c02300e5189e31381dc99bb12dc2d181dc9997008c68842cb8596332a5bdc2a116f5335e0a6813d167125ae1ad802b005e335a4a3ccdd12d603c44a34cdd81ea03dc495494193d633744a04d83879213bc22f4a31854604f4095470185061fc237dc6fb0e010b3e56882cf08e920f6660833c8e03211c380883c906f096c12c8a308df720dc37d4807868e360c69d46eb8dd61fe4377c2810fe51bb6377880705021bb2377c27d05061bba6ffc4b706d237f626c862703bd37ee22186ea9bf30dcc62b470184fe1c026fbc49d025530ce25b83691865316e252843a8df7316c37d483785060a0441b4df5819e311a6f9c00d000a05826d1c0cf1891165e2cb8da29be3314c54e8d8a9bdf0e0c63f4ded819e1a1a6f5cabb037937361a9861d14fe31d42ef80871b9931f6266837d18f937a655485de9bcf141c202c4050ac1379614e8dd685eb060c103830084cb0bd41324785829607523abc7570f0918ae1b7862a986312b46184de1895a074a417cde11b091d5e41787569bc7029c4c5c1470399049617b812492d325a44a080e513153786007800d01c1377e217842507e1049609285858b0a0ab2177c29d06de0bba5e2c34b17891b1e3638bc89bbb0d1c1848c0107272a441c94bd98b422f62591c1731645376e0c2804303750556256835f014e055266cc37519b136c61c08db09bb3131464d4d77868e177a22cc5b108b2121a6a3cb391aee0042234c13308d118ae31586511a8d375e10b83490c91351e14e830b1a8d367e1a685e08cc713146cf8caa85db0a741b28cb30cc60bb26eac30919a1369e6d381c29ba70e142658dcb0ade17b26e8c5b716a9373e2dc85ec9b9b155c1264dcb899613cc2e185750bd937262c3845b055936be143837b06ae36ba6e3c2a905f914ee24d853a88bb11742c44acd94f61afc56642c38b2a04cc1614dc5889e10ca697c3451a5d370e1de83f69b6b))) (q (q (ReplayFast.packedGroup 6 0x2aac3414ebd85422f7a5a0ced50c51082e611820b00a22d0269bc6bf1a6d323e6af8a8f1832052424e809f04a63af419b812b1a8d18ae3158af88c5f0c8c686460d84fa2b622c9c6c9016618bc633458f8c9e11d22a3c4bd06ee0d041cb865f0d7e17a42f3851d100e2fd42c785930a8d1156143832108a908661bb8d7b191e383a05fc0bf0c1a086277bc5a502ca39e24c5c69b1315350e30d86810d6231d46a184d89deb140c01a42a9855213ca779c5bb0b6213ca6ecc4531bb13bc61a281730976191a765c3671d953bbe21f84d89ddb1c0c26c4eeb987a32aa774c3c712512c2e1cd8331188911ae585846a9d5f3abc1cd4ee78b2a0caa694c07d036a34a400f80109dcb05242cd8c190d36061403081b49da7179c2f485a50ad63b4a771c35f17b923266af8b3887272bdc13e83928317116c0c5814111913b861af81cc89df05e40c1869a818f13bc060c0c70181385e1be8cec83c30e1c06981e0992f0d641be8c96891f012470b848e9dbf01243024e2794fe18746488e27156d18ce1af8ac3013e0744053863288cb165423243ad875e0eb40028e169dbb04ec6a34edb877a2d242e683f69db3009c0e841938542064a610c2a1062a308276bc49d16753b5630e8d6a9da70ef4768cb6108613b3e25584de9d9b16dc5a44ecb850234ba6dac06d03710bae1de8db4802f0bac00b4ec985420c5c6c485b315ad10b61b58217068610b2763ca7b0d7e3aa2639ce7b0cf231ca55ece45095a2af2597ce45098a12b42298487157b0f1c597840108062af2762cc011c5e1aec2498ce495bb27ec17389c49307013c56e422f930608ba67ec13b0d35253e67e81c4820f113c083894e9d8708840424de1802205640af809f1bc13b0610d827895470cdc55140718216007c0218b1d17e601c2499c0ff12653afe283854d09e52d6601f8b58839f07340e783311d7b126c0f24cf9868233e275dc4b719f52fde35f8a7b097a2fdc0ee4bd597aa30025bdc35b16f512460b284909d7329ec35f8d9b17ef2fdc64a41a98352252255ec5971579391622984c5078a391275bc8650ff2189c42c4abd895a2af45404eb583e2330229fc03900f614fa72dce5b03c93ace1538c268a0b141429283e90a893a961ed886e89c30f2c2704dcb804a01241f28072882f157c20b44ef83c6078424d84ee92e7008c5b644a39d4a2ac2117c22f12e50bb61a082ec85d30c5c17444278946109a6dcc30b1b7118b625b862c90a300844284c1d89923072189c3790625321e18b8c869b6714146d942ed86120bb26d3c34b1b4d0ba61c082e880632b540184bd9870a372a06fc38701bd08ce1a88232928f2f2c4a34bcd89fe2f322c4c32317b10aa615485889d63114c59d4d8b86d2362a735ce6b09ad211e1b48846966f0a9c0bc8b369d5f0cc463f4ead8886189a68ec0911a393aae1c4833c9d53319c12d8c1e9bab0f2421a4cf986d237545f840e9868a0da425b8e6f072e03a467c4427894a109c2434e1b86d6386a639c34b18e518fe1de863e9d4f2bfc0c08c470846123268dc31d1a353a9630e8c769c4f162c7134ea3819e3a86225868e997b16fc5a4432b86120d1c65e85dc85870bbc19582c29c670a741614d9398ce364c60f4e27825a38ca497c4b7125d188e3118bc69ba3135c33c8e26962b135c33c8c7492c3107c58a4935964e0b722a4c5490431172e25484530b962a02177c2ef180110b6324842c85df1af43338e7e81ef131c6e840ef86120bba076c0ed01de03dc49a80f112c134ce025805316ed03ee07d861509b102a600580050151191e32381dc996332c45688d329d3f0a8418a82d69d3b02446bd4df186ce09f46f84cfb86d20a0467d892e9d3705a466e4e99819e1aba74bc387019a078274ac56b08693a4e1b48e918abe2fd2730c4431c8118ce1c3863283b305940ec4db596d610d40b2856b169532be604868285c70d642558afb05c60742650c4cd192f079c6b08c9698ef12cc5834c1d88b6062c24542e385c6009c6504bf5868e2fd41cb45fd896a17f46004b3b877a24a254bc21b013e035c60e460f864606da2b6c60f0ad92a0e1a28e611ca51a8630e8a7f1b6918ce2618b3b15060792101c61d14fe324454b85dc83db0dac63d40358aea31da00bc017006a07b410141ef83de15fc31986a10b5521ae0358065002118fe34f8b48804f01f40138a828c33079c277c33103a513b62768317054213bc2738cae8a97086c5578331049505d62a5886a823f047c170863f0c3205d209ccc91027231d21d8c02507ca0ec2747c31715b53a3601283ae99670c246594e8b8abe2222744c5271a9534862e7848a87b30f644374071821601c2498c369068a071430e89311a4129f66618a7d19b1393619d833505a50a1611482848d37028434d4b4f9c9a1d724c3c009169d10464c384111302102c4bd4411881e1044527498794ca261c2068a549d0f11241fc4e85862a2ec223ec47d14153a0e23d84989b170a0c6c54e818c7e1952646c0cd18910576646815d1ca509d610d828904e939fe1a0830f072939f6619856904b62bb2729c3451ca539e61bc8e7886270c4c56d4e7b896a28e273cc31315ad2b2e5668aca947f0d645c6422f845e08a451f4e7788a204cc717431986322a9a668ccd11905397672e8ab09bd337a460f4e7586ce0e5a739c06d0231) (ReplayFast.packedGroup 6 0x161468b430590e20c143ad472d888619e4301872c8a230d5c11b85108e5b01042f88e231e2a2152372cdc9090e122c1e38ac68cf301042648c970cf221c430a88548cf3010464e85f10f221d92020cb75186e0102336cce50d91064e26b8679192501060c9873709a201042fa40a787e200941fb40418326110c0208e67104a12dc26c868114f624bc46240418286010405385b71ace1b94766845b0b6e32a41de8d670cda14340cb80a9008a3bd2375cb510161064e0c9870a8dcb0a8418b8d151ba51b4e21f872c8c4f0ef467541938326189c07388028c5f0dac1b2881e83272ae40c9439f8502212a0c9cb750c4e01040c9839f0d05064e02081931ace19b438184da873f18747078a6b010e04b42db8cc90d0e064c6b380350cda10943178d0d00ee0e7c4a046a785021f2a336c3bd0b6e1a1c1c58c3719523074622850c8c4f029c3db45e3850239d22e2c6830d16199c6b743b987721cf2287c0250d550106020845309a2050c76685f489c71b8c6d2872287731ba46e087288083010405387270e76370437342b385660ee41e78e64877328341ee8944856727f450183d712850396012802f036903861988248810700bc0b0404182860ef40728e250886050c2688041195216dc2fa404189a2020c26885f509a203940a183bd098a11640538181008206140b284791d9a16dc24e829705660ee42f6896106620ce40708d7917ca356a1dcc4d1079615bc01a8ec509ea176c283850f049a021c75b82130dd60a0449887a68567134405381810b6e3b3424e8165077a131422c8479060e06bc2ec83f51d6e0ecc1598035076a03844b042b3879613d41d5850916420cfc10986eb096e211c323421393d20ee44f740418082020e61b85f4808306040c283bd098a020c2fa83bd14120614262845907963b342db856f0aea00d42528a191d8a084c27a8de11422277c0d7804113f1039626885f5014e03940a183bd0796171450c84c5056615bc16f85e300f211e422c84e31d8a1a9c336860713662c0c4d6460790e21d745a781370e8103960a183bd0796029c03c84d1098a08942db8c3719522d245b08459024e1434343863f0cc6065c21e856f006a011476284f51b8a03941d986d3134e26b430389368a1b20bc6648b39084a15bc01a83ab1d8a0fc2072c5b719522d240938165077a131422c8b61186e01e426886870cc6065c2b78035015201147628dc5076614343138817127a03944c8462783b6189c05c88bc8da71b4c37286d9025e1c9277ac29712550396072896c9db30fdc1f98eab8a060ed2725c21b1d55329e1af80110b26329a6f0c3bd086234c477a83f6994f051c0ea40a7814e1c2a0a1c4d11c95029e5ba835f014e12b40aa80f70286052c72d809f03a9050e07b85b7098e114c2438053095a055c0aa835f194e050c6f04ca786be0742053cb750b6e029c61d8ca7091a2ebc1e38f209bfb12dc6fe4ca796ea16dc0538c3b030a164c76c8ca716913b665ba85b7014e30ec0c28593186e134476c81ad089e3b8614b89409db32dd42db80a7187606142c98ee0814f2dd42688f27014e392e2278703141d029e2db835f1692127422d8a71014e164c0228ed9098e0ef422c85b716c230dc26886630ade00d4762859f0bb60e7c7254f2796ea16dc263848d175e122c1e3845b1e413c962de8cd4860b1854421426b84d60c12791c3a51401064e18b81929e43164c5384baf893a2eba653c49d14e116f619d85bc860b0a84182484d85022132018cca700613c7e68a8cd4916b0dac1ba88b49d8b15042a184f28c2b04cc76240fd89b6185407e43c387860fc478ec5cd09193c6e60089109e33127c0424f1388b213ca6e2cb6107ea3712787c1871d0932ce1a08cb2957b114c55e89289cb706147894593813e396a175c185091201240da415f85d6164c76940a786be127422d8a7103a2029c0af48c98992062c4648d691e1e3c5e19c8d6116353c566fd8bd50ff9348e1e3848c9437004469185cf14353c4e0bd8010985f05ec09d81b68c1f357c3074a1b802221ac617460f8292166c60c809f0022061430747919436232464e87810992325c64e8791096a38ce2218bd486170c2c7194f11963635b2787cd6d032123260c588c89687378c6238181091a30745a1804f093a004403e8a709e1b311419b8c47030203546a38edd184d180e25b8603125d375e1738626929f0d144a742318c820d041b382170462375a72dc0a700212ec618b8bb09adf0d1c6d48c5483c335ac33c8e7a81a70e1c10d835f1bc6396c0f080d304a635bc0f34e5b82ee04ec72d4f0b86960712784c4ab1bc60d7c5f981d100163b72783ca7d0d192bce2218af29bc70d7c6f14ec9864a2a9a554caa918012e9604f849d174a351a34ec2870d3919362fd864c94ef187453b417f86b60a840bf83831892345c66b8ec8847708dc11d833c9e0b0df44038cec9e0705240db4807828e029c721468d897a0da41a38bf5100e0e5c2ae85590cbe1afc3468c029e0302445364633895618ca66cc21d03d12d065a08cd89b3f16546cf423384fe085c1194eff82622d6a536ca6d18e93bf628a8af10c713aee1af8ca09adb100c6b643998d061a2c6d483989bcb0dd46f24cd3861a334a346cc1f01eb15fc28e868c81d30d1c75d40e7926203a407380f51bfd3bee2218c349df3)) (q (ReplayFast.packedGroup 6 0x1242278c8b109e11db657b876c8f1f059c42e477b8f1e1dea473c7d918a6225246fc43f12391e3e26d86810d7e29ec3e588130f1e39746cd8c951dee22ca278c80b18a61e8a248c6bf14f613142788d9b192a129424848c988861cfa07cc0f901663602458c4b509b21a0c30e88459012314c3d048158892283a3c8c8bf02ce20523c7c8130ea7059c45e472d96361cb23a0c36f1de1172e004898a80e301c435242d1828e3b72161c4bf0b95047e18782c2807f00fc08f4175960205d2164c2d105911a8618f8f028b7b0d6c2de462f86d218ba32dc4ab1c61191e01e8874891f0f9424744e587de1392276c04312650bbe1c084ec85972a9c10d837b050e0d5c165421386a61a82102c3690c8d047e28f8204812f068c5a7406f823e025c0378213087e1e3c294882711960d1c1778e7d12390bbe21f82ef123603dc326c16519b90bbe25b834719a623e41778cdd1162239a037c11f087a01bc5ba463f86ce0dac1b488148a530d9c1b4881288631b0c3148c95183e366c63385a50ad605940598eea812f047c04b818b887e243204bc11f012e10f40378825118a24641b9812480df13141de84590b6e3b346548b610c7e116c2188de1009615bc76280a7002203140374097823e062c04b442786a6393c341412598ae2bb40598752812f110c264843d087e243439b80cf077a049469384330a52109a045cab70afe31d45718097011615642ae864c8b0316fc3a0411f96ea1e4446484b706d2047c26c86810d1629ec33381dd02ca1dec6448e7f108a321c459411f8f22232408f84b709b21a2c33383690d0229ec64481dd02ca16dc6ff885d070a39b41a38e0304ae196c183829b05fd047e23c8369096e13643408a7b03ba1a2c333868314fe37fc05e8e6d068e177470182570cb61604158811e9193084c401462386ce188a3c8c791118922c60b28c868f23084c3c8882506e612dc26c868114f607740b280f7190e211e25b882f89b21a0c406ca7f1e36238a3c8c80d0f21207e57b888c901b12dc26c868114f61e2c57c88f48f23084c412470f8e1e1e4439042139896084a24ace3d17e9084e1098ded16e9105661a8af70abe125420a4739913a38243f0428f851e1ce21a7c217069d1e4625a8c348c4709f474846199cbe21722ddc13111bd0e4e6ee885c83c70d1c1c94191824a16ec31f418b989637b410941538992062c0a980a1013603040c881e282a713240c58153018e0644060850c869f0d3c14e862282a70d740a981cc8b3f30a43ba450d83ce0ce478c86188943359c2cf84f2851f231c614889c82eb2ccc0ba4213898a20343c8845907960a3c01e847909a217d42db8ecd1952116c28686870942065c6ae856f006a367476284f5125631741094791851e13442278790901f173c246480d877a1344227828f077a1e4601e8e0a8efb0d1c735428f807a0a3a349ca7f0d251dc62438423141d1d4e2b58d268dcb008c0108e4d1ae11a7e01283b48d272f8c53b403d807a1c2a32bcad116e6092a092c3bd098a349c21a869f0249005e28f8016816f396c59d40b5816e02d42fd42bf85760afa165c2cb0491183e27f8dac8b0b35ac3db454d843a0212289c025004211c2241c04500922f8221ac3bd16ed10060c68eb2873b131421a843316c210042948b1883970e740e541db867a076c2c2848a88ab388c0ee8802833f067c4a4441b89ce2dfa1e1c21b1aea01cc0118d4c80831a0426b403d808200f42f883c2882726c450b846314010fee599867087871edc0f0887c87471534655439d89b61a0453d839d096e2be4458861511710e763a9880e83971de43b885fd0ef9055e20d84a6824b31342be403d83960104092832102ae11541ab84d11abe0e844648337067234546b9839d0746113c1de803d1662090c02185cd07e900f626883a3089e0104092845503960d5c71a8693077a0f2c4f689e1141600f44c843a3808204940e5832106ae0e8419b8d1502ae0ce46b9860f074634c40a143a393e601dc02283c2873b0d5c1908d5f119238d430784c508aa17c45cf81d31b76127424f8663105e12241e3842313e62502121cb310096348a0e5c041024a357c464860f073a0c841ab86e5013e08f43c881cb19fe0f1c121819516c9090e121823d010e010413d84550be21a4c40685c90b9a0e8c0598e23088630fc26c43a3878e0e8c02b8b6b00b210f407e43a38b760f1c2628483094e0fec2008e2308863c4c26c85130d060e8c32b8412901b010422a83c7098a2d84246882f086610f43d3c84b0c06200a3c8c4c503a20b4c16c849d198217241e384868dcb1314020832106ae074c24e86e5054216fc17e8d151a2e2d2470684868dcb01041ab81d3093e12747218d5f1192183c2628d6708aa17c426886790b761b941e38489105e198c6dd8b331e491b963078d5f119201041ab81d31c8612745628b3b028519e624e8baf17a2121a092c04106ae19e4092821b050e0dec5538e350b9e0c9426286e506791d76103819508ed076e6e4833c824b01040ed84ad1566114c2628abd165e2d9c2e485cf024a11bc3ae835707420ce4327824a8ebb0e74120472d8022164c0424305843a35b20edc72d0886010433c8357060a0c944038c2f0286286c04f821d1ada074c059849d167605940ed87f2860b1cb41824753901a18543a947419de6) (q (ReplayFast.packedGroup 6 0x125c55c8497008221d425a84d70d021afc5e4885d09aa0d6471a831b06fa2f2c15081c51abe345c68a85110b660ed416a8b8f0626174c42884f907ea050a26ac37d06b2328442a8e7710e1125e0208875096a135c34086bf1792125c42e828706b238d224bc19308861e9a0c9c041096a135c3418a7f0c2a21d425a84d70d021afc5e4842710ba1bdc2668ab906f2360464b81e501aa1cec5c88e771abe1c9a0b5c0f902d612d426b868314fe064c2218e5115ee1b7a0c9c0f902ce12d426b86810d7e2f240b5819303c230d43e143ab89ae3b54341419389ae1a0c30e84f1186a1c4472a86de82d7059c0b5844307561b9a0b5c167096a134c34086bf179221740c9816a838b0a8418d835705a608dc65b4193896a134c341861d0b0905ae1ab84b509a61a0c37384d506363af43934167808221d207cc19301f2246463e804102d6241c0b3883482d70d64493878f038903e60c98041096a03e424b885d122a2f242d38db902d61b1447185ff17962a64488449781f201046f78329904a109c48a40f9832631f407c42cb95ee220207cc04101f221741b882cb0b4e31ea165c167106107d657b88aa81f303e41ac878f008212d40fa842705171db426b41f586f220c445588d306ee085c57b83510d62195414d860281f30d6407c41c5906a07d446b41938326071463e8918838b07140c98c7d0966135c34086bf179237bc47a41c58082245463e819380821ddc493891910660a2c41a84d70d06187474d81f511f2064c24b83290f220b2c0e2428b906620d426b86830c3a07d446b87ef05162ac45de88ee8eef01044198777084e209421384d70d021afc5e4881d09ae1a0c30e84270ef51e3e1458e348ef71e844228ab1051a2ef440b4777922a20cc3bb8831120a2be453d84fd0fd51dde41988310eee0a343bcc7eb1c1222aa3bbc3790fd613f471a83330c050336066892d1d2d1dce65784d680c7032c031477195ee1efa213c3771d350eae2138c8483eb0dcc74d418d8b7e0e041ae831705de0a846b38bb10eba16b4279818d05d236240fa801105aa0884164406f87560fe2020c06f15720102388c6df15621c4237cce450b2d018e0318118808301043b1412585060d0c73041078abe2022020c041186e01ba020c041024a37ec0928041007a1dc440581070df11dc6020803d096a1c4a3b6c68314fe11da092c0410eda10f4221873f024a1c0a3b6c041096e13643418a7f15ee00f442047538d7e29ec6cd8d9302ca3492389cc350fe11c3e1c08b108d0b030c06480108c4330d444d461395ee1e6a26dcaf70f7901060378c3700822dd2185c3311555085600f8074808301bc1bd828b00820d647388e350642173c3c78b2f10ba205c185882a83271a043418a7b0c3a2be4473404180de0a2c0c987a10be212dc020821514f62be442e831b1b621fba10ac6b115ee1f0a020c5f106f6086c3f784b7159a01020c9c28b1c12064c404828b032617c426d835705162aac583419386a638242f8837b096e064c45784fd159a085419d88930c070c6c5dd44fd86a6350a0c9c4b7032617c41ab8aab1b5e18a4341892515f213642298907197a237a24bc6810d0629ec30e8af91562236a165c08705950ad61a8855f18a6026430d862109fa195432182b482bf05945ad40f9851a38d2037c0f90886057c112806f082b38f413fc4e9142901be0af80f9087e01bc20a88cb077a2bdc63e86b11026124413f441582be03e4037849718fa10fc21e8af70d6229ec2f8891d082a20d224bc15f01f210fc21e806f06ea31f425a8af70d6229fc35f84311da6209a20ac4b706e6077c0ee80b302ca36520afc0f90886057c01e871882bf03e421f843d00de057c4658c7d1026049413fc5f111ad04961bb812482bf03e421f843d00de17c40af891d18fa064441a80b31bf1057e07c806f18fa0dd425a843f087a057c413866d1da5057e1ba84b5087e10f42188e5104fe057c451828d014a125c6fc427f824a1f8a07cc27f01f2041e049841481f303e4083803d00de17c4387427f81f2041c01e888081f3041c03780f904fe30a42f8803d115d09fe07c85f10e7d03e601e84b506ea136471c86830b4a29fc30a860308ee132407c81e10f860d646c08cdf093a1dc207cc4d90d0a184c13f809301f1185657b871889e330d438944db896a20d223bcaf71011115657b8882839722cc55887ca820f20540834195877a12420a9c4491b29041e0a9806f020e31f4409415380de041c2f888d7096e136434081d700de041c2f88153032a37640e58321128e1d4c3bb87790ee60e946cc89f4832b075c3bd4153896e1364340837700de0c6c458410780de065408385f10c29041e03784770642065408384db0d0229ec2f88d8f06ea13c40a9894717962174413882b074a27d4173845489e31a0c30e876d051a31f4278476d94ea0d5419b837d17be1e8223bc19500de17c423b861598fa20d223bcd8f0b4a31f430a4195820e01bc2f884db0d0629fc3408a7b08ee065442e828d1a8a1db223bc78f0f2d065626d86811d8e27b2083c06f0b7e312c18d837909b61a0c30e85f109a211dc30a835506262b5c0ca818d177a0a3427484f109f2099c4a3869b0822041c0e946158eb2205c30a8e5d10562cbc3d0447780de0c6c5d681651a3211da47cc7d902ce1d3a458cbf709f2) (ReplayFast.packedGroup 6 0x5f60be8c7d16e906765e488f482fb05f40ce887d193a21d4191859f02fe385c68385c91432169c42e419d82fa08cc48c819d007a21d40bf873706ea23d42d384431c71067637d819d0e6e0dd425a889b042e023c620825f0c3610f422288f50d7e24345e48ed310e906760ce832106fa327418f835509a2167c0bf820b1c2e13340038009029a341c0f881e70b3216842e485d305a606f422f84af1b7a355c2148cad085614d475f459f86fa0a4c5524321863e2a3c0a48c19191e126c3208d8084bf0c5412f419d833a1f8425a86e3064200f40bf87dd0fa62f24364866f14710c8661487be84bf0dd41508c491cd231e405985a503fe179c322825e833b0c8c0a48c19033a34d400f81bc833b0d741918c8f0cb105f6119875f02f9063e07c878a82fb05f4119819d01f21d1c3c68375096a1b5c02088750b3e110c3b48aeb0b4a169c0c78782833b0c8407c874d00820df47388355099a36040f28d6101aa33fc7218e47171606720bec17d04661d7e07c8c7d0ebd172e5e4878282fb03e43b281e10db505de06784cd18fe3a64198817702fa1a6c2e5850d1a8d1c4e7718bc31bc604ec24f871284a731fc19c8e9919022fec129476b91ae2f2445e431b98a61daa119c2331bda0c6a3b2c0f90ec91db63b6814d0eda060403381b48cbb169c5e4865d194908ce425870b04661eec323449586ce12523ddc367050212562218af4846708cc1b3838f0df612523d3c73d17921cba119c367050208cc748888884671e6c18d83230466052460c86870c831a940de423385020d9c1a385e30cc219041198d2f0f8517e62dc85f88f3703e43b1432989660d94194475b81f21d6a3c0c0f90f011e461b48cd08f1f019c0d88b808f130e142dc831d0d6f05e46db45e1869a16542f084510d6d17862ca85e08eff002400281a08ef7257c4ab477980da31623bbc28d17191db6623859b0181094e0338252854f1b0c3148ea8827f0a9c09f8bec8ea7102c4f347439bca1b0a29fc31d16b904d608e81350a7d1ad636880670d691d062368e86819b0a2410d80cc8e27029406080c702fa1cb2388c0cb00211c3e03081ba8dbf112473946d198fe3a6419c817702fa094c5fe8bfa8d8f0dac36346cd853a0c2459146b59d32033c0bb817d17fa0442310cd370ea51866080810d0a75155610f855489df30e40a584ef036d033664680cc8c2b0e146e7461380c20042301c2a1176d17fe0368a8a80c7112403145f9870a2b6c56b8cf30bd9076605981d9036904f609e814d0021170e0b28d52843b08745fd45b3888e0ef45948b448b0b07c400840038bf2000a26dce99019e34cc26ac53b0c0a2dda233c55f15ee119c35c4473895211ca101c3530405088619a822119c111de27c80b31d2910b613e8309053a10b2234c3090e810b2e1e284f285931d1c3c481370efd09ae1fc852507e507d60fa809301221d0a0fac6cd01321b420f4c091016629b209cc11d0271072e1af8e4a83130dac6df8c1f068e35bc1cb862918b5050e2ca8468805b0d6c1c1831705422fe401682d51a2e345416485b3031103e6020814301f219843328a7f0cde32140fa40f981f209ac26a80f9039609ac0a1804110ea37b4642868314fe0e3c37d8ad90595072e02080f904d6050c0e58c850d021a0c53d8a7f190611da0e5c1cb09aa234a0e5c60d1155050e02081430cca19bc0e2cc8510e9050e07c826b028607a46778ded0c32072c0e284db119e047c45944db8b72321c5d98cf31991072e0e58ad883d309ac02081e910e9135665f861883d312cc26b868114f6320c40141cb85021c2a0a1c14304d603e4020834703d2135425984d70d021a0c3458a7b14fe199c64186131a7e136c2dc8cc90af6072c30687c289ab0d1c18987c90f822bdc35e86671a7e32fc3eb41e9828601043bc8c850d061874629884083972bdc3dd414381f209ac0b384b309ae1a04341868b14f629fc3338c831a76397c2c581cb06b6050c26a8cef03d222f226ac5851025050e26b868314fe34ec2c5868b0cce397c1b38ad904f6050c0f48802839712cc26b86830d16199c3408a7b1906187426a8cef03960d9c73f88548b0b18743d08d2b15560a2437b41e996f60c5c0f489028a2335ac3e144f195ee226a135c4f110cd07a61ad8cb7043a0e141508d1703e607c42e181e9199209ac35a44f18be203e226ac7a11562205a24bc2210e1d0fd644a860d117d0d0e1a18341111503361c380cc86530c343be431b871e2dd2189c6230f8103e626880f9071e17d20c4ccd9171d050e53f83470bbe39ac2ab83071a121eaa07cc14310d201040a180f90312245c221862081f3062402080f90286245c26b868314fe25a20c9c71518a61b8a0c4c04101f2050c43a81930e6e39ec34086bf17920c4c47a835f062e0a846a88d1506520e0c68b85b315b62b5c0288189163632da189c04101f2050c43a87371cf61a0435f8bc911ea064c020814310ea0ca447181c51cee24420c7c31705420e0c56b8d51031e06240f48b391e2107161c18eba8327010407c814310ea245c26b86830d021afc5e4819303c21eb20c9c61d0dc61cac558872306b605ae18b8ebc828721f407c816b0082064c0a181c5157221d41be835906260c841498e708627110c25a8c351112328473b88a6838b010443a8427096a064c22187130287))))) (q (q (q (ReplayFast.packedGroup 6 0x2562f8800390820abc01f884b006a1e6c0d1816b02da0b7c25984d70d061a2c53f86670c1a1dc425984d70d0629fc30e868106e633740b78c570176085c1a98c750272025455b858d000505ae01f816d06f20a841aa82af10960dcc3cd8323006a12cc70f8cdd09ae059434086831cf20bec5dd82e702d61ba2173c70f171105b6157803f006a212c0a4c37302d904e61a980fd94f604e40ef408d91ea2fc448a403f8f362e6455c803f101213a42af8a14807f1e6c01f80fd011a0524173885d10ea2fc4604862885cf0da40b688aa831b22ac4578d5510b905b666e817310b905260a4835d05420e041738e9e811b03f41c784d10f3600fc0a4808d0be903f63cd80fd1826219a07ec79b007e052407e85f1011a21d40b684b709ae1a043418a7b14fe2fc440f416d87120c8c0a4835d05420bbc74f8d8905d103f63cd803f15720c8c07e887502da0a64642868114f62fc448c8db110b905b619181491c863674055860303421a8207ec03f096e135c0c6868101fa0a64310891881fb1a043cd832302922a3c721837b154a127424d8087037a09ec64d8059082a232407e40b59d8a176a01fc0b5085202d43e1803f04aa0abc3cd81a302da04d61b48353096e135c6198cdd0d06187409a813882db02d401f879b0e32304c44d40b5957202247048798800712dc26b868119ba315c32a8039000502361918d670b6e2dbc2bb8571198e12846cb85da811312dc3b9403f807e111425b84d70d0229ec3cd8323011202343e2837718f6366c2d281651d0a2b743de408d896e135c3408a7b186e21d45f88cbf10b9022601f8445096e135c34186810f360c8c0738491011221d404682a11caa0e045dd889c811b12dc26b868114f62fc4449408989221114073803f0f360c8c12a84790856226c1aa84b709ae1a0c53f861d156e2b8c1a98c7517be13ec0468089053602d444a888f06ee31ec576858d087102d625b84d70d020dbc66e8c570caa05b405a854889231114073803f096e135c3408a7b186e21d45f885f1197e223201fc4eb088a12dc26b868b0cce362c621868114f61e6c191803f10ea1f7c5f8837b10ba0a845dd87ee807f13ac222879b064610ac42e836f19ba12dc62184d70d0629fc340825506a230442ef87ef0fce16442ad8c7b0922366401f8ab5145113ae22284b709ae1a2c3338d8b188617c43ef44459572202455c87a11c0e023a215c5bf1e1d10a655c87f088070a0c2b443bb82e6081202fc2a1180a125c09e404b8096364201bc03700be0eea18dc04106361d2a1bfcba10d050c7e1ea8a5c85d316645c242e78b5a0ba2153c283108108d63b38bc90edd06ce2e5878c832313ac27385c682bf05f43a84035909605f401a815f10620dcc25b83550322191c146842b063e11143bb8aa5066e0dfc3f58905124e2f7c33685a3054e32540ee82e713c90646425817d006a057c418837306aa10ac18f88ab042e38243f581491832021c57b83510abe08d20afc84b032212dc01a8041063e0d54201815f007a0a3422287b70d262c1a0afc373096e010418f8589036617e45cc8e09114e057c21488a28bf312dc3e187ef186a2bdc21e859b94fe10c22c4c4e91c3e38f450a44038be200d2190ce3d14fe2b8c3734191806a010418f8355109605f419084030be2166c1468aa5066e16243d0883517be12d43418eef0322209a2cdc7a11c122022190c03500820c7c425817d088a0c840d9c59b0292306404d80a10d36396c03081b28b3f019c3094587804e06ea11ac6b10d721954321829b1a0a08d229ac03d0dc6382438a44459916191a01ac03510e910ae07c879483ab32d45344035909605f40ea836700820c8c40184b7006a10ac1ad844504f6346c3db885d068a13f43498a7b0cc2077c5348b0504ae35f2222c4b715b23394332442b82fa212c0ea8803085609f4420442b868e15a201ac80300821344772803d19460a542fa80411dca00f40a4832309a216dc01a8c21089e1c0c42e8a331bae2902214ce051e45100e01e83218dee30a440441d5904a12dc1b980410646075477287df09fa29ec0ef81dd016605940a9890d19623814791891083ab00f439b862d1135036614a8e3d13e100d62db835d1ace3b3406c849d094a00d40ea8d010cc5064626283230b36359c1de8449032201b419083f7019634c42368ec517fa0ecc5b88cac86430ef4224819100da0fcc06580c5076604f416c42939d9a112425282928623114c26283bd089201b41f983a9016e100c169c0c50865057e731806d025a057c0dd422786d20d1c25b8c850ad21df466e86810d0605cc0b78a7f062234ec6bb86530b1a089c740413586d212dc340868314f6187409a429380da378209aca6903be04d453542339d560fda09ac1351c1d05fe0a4831f06aa0de41508a3f04762e2a09cc0390272070a0bec23302fa05fc63e88c482ff08cc0be82931166231464e88750be2167c0bf871f0966110c26c86810d7e1daa149c75b02fb0a4c63e817d0466238a149c17d0dfa05f411982930be2238a149c17d06420b4c149823302fa3c144714293852605f437e42ad8b0e0ab2149c2d3085232740be88750966097c3e884431882222212fc3250526097a214c17d046630a4442432191de07843e842d382fa1e0212fc37d1ce105f60be85f10466219a105c3170bf1) (ReplayFast.packedGroup 6 0xc3fa822715ee188c35e866719661fcc3fb80d1063a1d740a980a10ff5089e001803301b21fd40c38af70d7a199c65987f6814303640a48033044e021c050809b19fa1a6c72d81b5184e100407f8109066e0cec296836e844f05240198c390ffa0e946578eef0926119457b416d8296114c0b68b6283ab0da40ea4125824a1c2a06cc0d906d205241a1822681b303640198149044e052c5b1808706dd036601980d906e30cb437b40d996ea000c0198149044e205c17a839b066a217426580d10af603621b7c4671025089e1aa887510e2068c113435d8e7633ec467435580661ffc0198003069f20ac17d88168687052c0eacaf70abe1ac46278a7b060e0752189ccdd1cd605945cb41ed86d232142288681093239f46198aed03da33741fe83ff007214742b642f5863a13ba177c90911ba166c60042ed980220fa113c2fb044d0b9e728862885bf244c6e088e4856b37f41b9884a851f0ddc1b988c684ef000c41c425f8c3a314a09fc179027d096e60087d483ef37fc720825b0d59078e0b28204832705e40084177863a060c0dc41498f6e3824420413986120eea06cc38915d209e42d281ff05d900fe18e82f507021adc0084033806617c409c403382720e2c06c803f029210f4381803302961a1c61c8ced0d4a00ac67385d7037900ce06c80ad007e0524381800302720e2c34380db01aa2aec676806b0065058e01584750baa37aa0a4c03f01b204e455c82950df60522019c3a908ea07dc019414989a227ac1c58ced0d0e113c2128d6518a104e609c8163029204e401f8875099206045aa8d1f02ee110c2d283131c7105de01f813901b221d458584c903022d5468f817d1d6216940a481770b7e12d445a86d30bce1b0c365861d0cce32cc0c94177807e04e406c8875161613240c08b550b4a052470a8534829304e40a48163993a21d20a4c163027200fc43a8b0b1a3e05243e2889d1d96220a0a4c03f027221d468f8b0b02c6052404786250d7a1ce4765845482db052c256894d08e21674592416381b21c3209cc03f09a204e464f85f4827304e425980d9157205f40b18c73115e23246204163957204e43e18c290f95052661487cc8273133406c8ab9151205f439f87190e3e04e43984009801201ca06ccded01b2368c42e40d9807e37d40a48ab902fa3abc0b1816d11560dc40be80d9056a085c63e88c282db22b416f88d482c71f043e48c7d02c61f720a4cc7d02922f243618a7f02da13c20a4cab902fa05b401f8eaf029231f444e82df118d05b6259803f1d5e2ae40be82e906120d940b68cb31af62a7c332840f17a505b63e281e30f99052663e87e081b30dc40b640bb868209da01fc0bb1cce133c06c814910ea00fc55c84b30be205dc37d825f0e5e30a4447425f86da097c2218c2915ea225a12fc71702c61cd20bbc2e70e39058e18481e281b32ae40be80bb1cce21d42598e33017605242f88ab90df6036205dcab9029202ec12f81770176058c0e7887482c7058c55c828f096a0b9c0be8d7f1852225c4478347050209da173cefb10fd0a3e4548c2911a105de0b181490e75058e0b18ab902ed073e62381811e1a00240a38d29039d05de2fe817c82c705240b18177193a347c1474177829221d455c817d096623245ea41638292000c1a1816310ea311468f8c4b06c605f40bb8e1305cd05de1c7817682c7052455c84b3071e05f46bf8a2502c605de390871b1bba1cca0b1c0030686384c0b1414982ee02ee0a482ef017617c448840bb95720bbc05d88a70e761f9c53788ce85df0bbc733814885df2ae40be82fb10e90526177834f0292327455c817d06ba31cc1aa891286bb0d3c55c817d0696052464e82ef01761c7438b873d0e6a0dd43068217085a1984324872f05360e0c6304149869e0bbc55c817d029231cc49088a90966310a0a4cab902fa0bbc05d871d0e0e052438b4355915229bc468434f85de1ec2189c5bf11690bbe1778ab91b8205f2177c2ef062632743ef4313957205f42fe87ed05f7353c64242ef957205f41458341071e02ec37387c705cf2a441cb428b86ce0dac3e6416b8fc22f243e940bb9bda37bc1458ab902d631f46fa817d0176248447e88a5119a10b448740bb85ce02ec48942e785ce0ba44478df111710ba65e48a7319650a2e55c817d02d61fa46f787d5051637d43f2428b97921b2c3338cb305150b9e454890106ca05b61848c9882d72ae40be816b1b4a0d2c30d861d0d7e1984341816d190a05f417482e7151212c426b42e9988a0d8c0c08c47189605f4659839507ea0c1c25a8c030b4a30740dd806701810b9e65988bb0c1a22420b5cc7d157237d46f7816b0fba0c4c3e442df842e0db415a40bb957237bc46088f101763562145cc7d0fb509de18486c682db31f4001816d04ee2ae463f8df51bde0d8c44c88c3069e23ca13bc17d1a3e23820b6c4b308a205b401f81371bde3a640b2865d111a2f1c30d861f0c3a126433a868304ee134a0b6c003113a305c472416b9d3205943f7865d0f5505266bf873d0e5e1d0c3d341399bca356205dc8971bca23c204ac77f1c422afc057403f957205f2001c003055e00fc01a84b302fa0a2a001c2af0f36000c01f884b064600d43018148800702540018841055e00fc4258373006a12cc66e84d702ca05cc341868b190e29fc333860d103d)) (q (ReplayFast.packedGroup 6 0x22606c875080731e6c01ac03300320a341ab832507420d8c2f8818d025208740448039096e022c21e88df087e023466680350d8618a421885e918ce07742b58837116d023600c8033051a0d5c045821d007210f419283a106c60a6c08c408b807212dc00c8033051a0c9410e84d90d06022c01ac61d06ae0e8419b8dcd18ea2f7c2858034811700e425b821d003200cc14684d90d0618741ab832507420d8c6fe80b3037a07040884089864a01be36f81530ef100e60198019051a0d5c5f48802806b021c5cf4019806600d414480d117fe006404484b7043a246401c806d089204540438b14807300cc0c5821b096e1364341830b04f900d600c8089043a00d40368039011603f409280f7006608740df80350072022400c806d011603f40378683011a18746d2884b06a60dcc04c832311c501be2658449013a01b418e85b90f121854105856f0aea04740c18793002217045ec8ec500dd047618e83011b6a37cc10740fd83ee0b7c1a983230131022e01a8019011212dc04584d70d021afc0ca80bc811700d4224801901120c7468d808b0d0203de6428914811729ec35f8eb918ce11dc60f4039806a006404484b7043a118401c8919016a023426c82e7011502363408a7b01170a3c5f888f4807300d404484b7043a135c22480fc806b006404484b7011600e423c8035031620ba01cc0190316087404484b7003213f453d808d0072022c0448019096e246415d84cb0416238a01cc08b0032022401c8479006a03dc21e843f05dd03de23c8035108d00e600c821d007210fc7288c77121500e60448377003212dc10e84d9056a38e435186810d06147453d861d14fe366c01c8293122902f60ce8914811708740448019196212dc04588c5121a238c48c837309fa10fc53d84d903ba1a0c0b2861d14fe36a407b8c91156e369c48a812d0b162fc423a88f515a20c7450e408b843a022400c84b706ee231448684fd087e29ec6ec84d91bfa38e435181dd122a1a0c05e851d011503f61bb86810d0629ec35f81df183e02cc2b5853b1706080a05ac4cb0169006610e8089003212dc7288b0680330da410e8345096e068c0718dff1cde136434086830d1629ec30e8a7f0cce29a47078a6b160a00e408e801900f604d412b8227156e03f432a858d0bf60b8414f413586d20ab409a4089900600cc15e827b043a02246f68c7f04a637d41b1843d10ce0d2c70c8e1b096621da15ec0330d6a200a15dcbd512210ac645a88c706da23da14dc0b305350ab61a5868319761a2a14dc4b703be37f4314843d0c3a33d408d40998132170c66e428f92220c4448a42538da2028c129427d896a2b2a10ec033043a0a341ab87b717ce02940e68807022204ec118c09d0e2102de22d80b6843b219c3db8033014a0d7c0e6813b1bc62f9c10e8347013a00440658111022609ec21e8e40843b1edc0198ac119161c4c5f38817069e20ac41885950656087205ac31d0b7218542b785750b2e2e1c05a422786d212dc1a08dff1c82136412b86830d16192453f86671a760ac462a421d8a7e217202fc31500bd07f62258e2a83ef0da4147412986ae1dda01ac2af006903e609482ac813b027410e40d9834603e2066c27d0461028624d8678811303340be40338066089c0508089193e07dc40484b701b21a0c30e8511064107de0fe81f7096e022414d806d0142327c11388af057629ec6cd8165064a06ea15dc4fd0f850a6e05085f1044e02840448c9f0066202425b88af06ee1f0c45184fd087e29ec6ec84d90d4637f471c8d9b11561a0c28e8039011705bc30e8a7f01150a4e0b7808a84ef08bc4ec42279c1202840448c9f0f6d07f62f880a08113022441f8089014217c413b85fd115d02260fb84b701123bec38541f78066200a0eac5870379054e03685871cc5026625b837f09ad022604480a10132075401980031a36200c42a8349109621c442e8373042e1acc6004099806607dc0a980990f6d07de00181e389d23a2c50a408981120d520eac359031b0c9460d41538f42305c4154099896e02646e84149889e375205fc4b3096e208a050c8670142054c05f84b701b2000c1a38153014209dc0a486830d1629fc3338c5505da052c69d858b057a0aec23a81fd136d036626c84430e3102fe0a480a1017e06340ea806d01b214fc4538ee7107507560c680bf0292054c050816d114612dc21f8bd5107d063600180a1111102fe1a3814902a612dc05080bf03aa063445541d580da052c73181b5060e078a0c6c34702a612dc0508277027202fc036836903aa0c7432681ba817f0524050815304ee12dc05f88a1087e13645ea868b114a199c17a8cb3112102fe0a480a102a609dc1a380e306d212dc05f814b062502fe05f818c83ab0bec447418d85f6227a05fc347096e04e41b4843f1bfe390426c8cdd1cd619bc0b28171060e06340ea85b9070a286417f847b0536192c19783fd07fe095c05f41d585f623fa0c6c4b709b21a041a38e4104f6063445781f71b62220206cc14b186203645b183a90136396a0a9c03301422022092c4c7077a116414940a182a602840924153814200cc1b840a1829202841b484b715ee157c74981d5186a1ac4627827b087a29ec1838a6903be059405981bb022e018467e40d98296114c1cd8b63036e06d4199809b00c21e3a050c0d90066) (q (ReplayFast.packedGroup 6 0x34c00c8bc9046a023c36a403d896a135c341861d15621a2c33386810d7e00f400c80fb1b52057409781b30c8d017e01a84b509ae1a0c30e80d3008202fc01a84b509ae1a0435f8033007a2f243a2842700be1e7201ac041017e00cc01a80f9006600f400c80d90e9d00d602080bf006600d40b38019094632143c380b50f1900d601e834d00321d3c3ec87e10652191c0744033806600d464286830c3a38b453f8da91b4e2adc2c582b701ee276a019c033006a12cc01e84d70d021afc5e487aa806700d42598033007a016400c87d909ae1a0434586bf0cce32cc764816a817f00f40af80bf0222049425a84d70d0618745588f0b01de07d2092c15f017e044407cc0ef01f2059a077c05901de191a088c0bf01b200f43a640bf817e057a07dc6d719661b5207cc0190966128c36e8c430edd03be14383571df23212074c03d00b22ae400c86e90f8a100c3d14041808221d425984d701d203bc1b582ad007a0bec3d840ef80b200f402088750966135c341861d01d203e401986810d7e2f2453f80ef017e0d5c1438aab04b503e6020887501b200f417d874918e61b62077c04110ea03a401e812905f605ca074c03d05f603e2069c0d9007a00d4323831a817f016418c8032807b036401e876280bf2ae402c403d807a016401980d3100500f602f8035017e355442e80bf006a0ddc25980590066086c071803d09a20e0422184d91bfa38e43518681016616942b58a7b1a72366c103820902ca0c7454b81490d6e00fc4358147037102fe00c887c80bf00e436780590066034c37b805f00b200cc01a80d31d9202fc074836b1aaa03bc07d885c81df00d402f8d5500b200cc0698ec9017e03a42598111152a03bc397411189661c94077c34703d903a639186f3152a355439540bf80be016401980d3006a02fc1b582e901de03ec3788059006602fc1a082af00be03bc1af814b043609540748a7f0a8e177c2ee827b0aae162c2c7824a81f700cc1af8111013e05540a584ad00b204fc01f8ca70b4a05dc71c80650e0503be0bc8034817f017c02c803301a600d40a980bf0de502261848c0e806b00cc01a864680b3036402c8135024a03bc044817d18e61d3202cc15f00660d5c044813501c60df407784b5099a385c6b081e7000e02cc0a7832517d237ac628827b00b21c0c07d414f811200cc09a80e30c8e05f417d8870826b057c0448c7d026a057c0448c7d02fa385c0bf814f000a001c26883251bd631440118703089e27644fc82b9135d05fe0198647011205f40bcc2fb0e0905ce63987da82bf00645ba4125824a0222077c0d901de00e402088750966057c1d580190fdd057e01c805e81f3006401c804110ea12cc1dc83ab0fd103be07780f900321e5a077c08902fa006401c804110ea0bec492408980720222074c4b7160d02fe6aa835f0222052c395831d027e164c0bb8047190a3ae43404089817e204c00c883501d2022473d868b0cce03bc0f08cc30f42327c41240ef817e01044188019106a03a4221881306ea38e42d3881d1cf61a2c333808900660d3c0f08cc30f4205fc41240e98dee02fe3858e1f1095017e39f801980321e6c02f80be81cf15ec1c4853080bf000c1c48a9300be086c34c857b064616d42e48d0716d209e417c8d4b0375017e1ad8315092e017c1508b8b180a161200cc0390032039c019878081cf191c00c8727017e00646778cbf102e23640b98eac817f00e406c801902fa02fc073884b02be00cc32386f70dde1252073c84b017e03a438540bf807200640be818a803303643b180e7003203ba05ac365055900662f880190066191c2598cef017e05e41d580330be2006432384b30e3e0d9c15684d91dda394405a866119661cc20bcc0bf0be20064019864705f612cc1d5873a817f17c400c80330c8e33bc1a084b3017e1b9c3e5836705022bca077c5f1003200cc0c6864681cf00e40bc84b3017e039c37b83ab0f41039e0ca86990b4a32fc0c780bf055e067407380ee833b12cc1a081390e6106560c784b3017e065437b86ef0f420e6451c4195817e065407480e70f9506560ca85c51909065605f86e6831f17c40c780390c8e00cc3c5418f807217c40c6c0bf09661f7c1d58736831717c40c540bf807202fa0bcc04110e904d606c86da817f02fc092c1250f3503e65608032817f02fc019879a817f00f443a84b3026a036405f8341055e05e437b844309b21a0c3458a7f0cce17743ac85e30b16204c4a68cbf01f2072a0bcc03d10ea12cc05f8341027205e4074885d197e212a0bcc0d90db602fc42e8cbf016a1c7c3818226826b010443a84b3017e0d0417d882b027223fc65f835c817f00e42f880bf031e049608e8032817f01042f880bf026a05e40c68699197e16943c58125104906362f880d90eaa1b5c70f877482f30abc2f8803302f2062e39b88251c3e23120bcc699039632fc2e480f91299054e17d8734826b04d402081c4826b1a0c53f85f11e3504ce39d8283114d0106020803d006504be019876918861d1a094c4e30e690496315885c823b049409d82d1023a002c2c941259bc633b419b835f039a2e940e8411d899a051c09d82d116721432088c4ad0f0903de1a582af03d6193c71f80f681fb0d041c840f7858238b2077c85d0f4203bc3e84099859216ec046c12f02661f6a045c1790c15) (ReplayFast.packedGroup 6 0x22208ec5cd187504460d7878e81f70fb4584400185ca15fc0f785ab00021aa431e8b1681f312ec0b48efe8007000c40840f780061d5a079c0030ec103be0018cce81d301f407f8dbc81bb0dac6bd403f89562a3c01f40d996762d242df86ea81a70cc45ce40cd800602d443c40bf80061ed205ac5ef016a38243db40b58f6e02d447584c1089615946e0891e81770a4436f40b5816a024c42040b590fa1edc05a88550176202405f881d06120a746068bd7105502fe144821b0702112c16e80d116ee1b7c33f826e817711a442e836b1b7e307c2b5831d070227ec6d48629108232e40598274816b215440184b906d60d146df8c95016a394c54f8d7b040a197c2048e82816b36a43308189109502ae23e8a18813f04dc2288c010d621aec24c8601016a2f12049c44b04a500fe00c8875007e12b404f8d0a807f000c01f80ab10f212ac57f843d0cb6226c049841712220e9448640ab8072196c00c887502da073c01f80ab065a2022055c039007e13a432d83470bde3bf419688af015623a47458887074a2812055ca7d1146229c44083a51802165434686b11a26281c13d885d0baa36c204fcd8d0df10226001886c80b3107c159404b8ef6012c53183db14a5012e1ef8e10807f0034019c5f30071003e00780b6801b0d7c00c88750736378c019821b007e00e425f84ab17e617bc0e8800d030a04b40ed805906c61694025856b013e21c442e808910a9027e43485e5101a1b0a03fcaa91929016654b8c3b1cb6348c008403f9bc60d7c2df8187007e2ebc04f81d28067047400c8875006616fc2db838d003221d401985b706be00e45f9800d0b022ccc025c185098a0f1c77485cf094a376c21d4033803221d45a18033098a090c538849d090e2ebc211835f039a06b45618ee1007900ce00c88751bc60d7c1828e5b091a30f45d781d1078e051c09d872c8033000c00c8c2d10f1006601c85f30096006401981e2803300e400c86330066205c561809f1bc62fcc2f788ef1aaa23641c08207007e29e42d2827b1855012e4718033807217cc03f80390956006402585d500b2088414c803302960e6c61c8475066236740158b2d01e500ce01c8059019a01fc2f7887d015603bc01940ab81ba00e202cc04b060e00e403f84ab003218cc1af8ac103a204b402c80e901562172019c0bf006502ae3668c0f1055016601c84ab06be07440968ac100960c1c03f85ef10ba303c492404b807201fc00c847900962ae406c80d300b202ac09680bb01df03bc42e40bb9c7a02ea055c0ab0c7102ee07b83090176303c09940f78bc21cba077c6cd0e0202ea06cc14b187202ae6ce80aa81a7006401c8ab900fe17bc48c834101a62012055c639036e02ac0d040d3897604e442e404b807201fc2f784ab003218cc1af8bf315820744096804b008e010c074862f01b2034c2b5827304f603da069c4b90bd21b0c53f8c0110ba1b34415404b80722b040698efd09560d7c0e8812d17e60064319807f0bde06ec02980e9009609ec07780f781762172077c80519f2396447d404b8c5e0594025856b01b212e42f486c50ca219a442e40e980722b0406ec07f0bde246402cc34d10ba016448840d990ba022449240d38cb600e205fc6c314fe300439d407f80720c7400c865b017e01fc0a58ac1035606f203fc01900720c7405f84ab15fe130432d847901a601fa05fc63915f611740a3813b017d01fe01c84ab0032088418e838108f202ac6ce8b13037a051c0e4807f15be2ee2069c4c1070212ac1af821b17e62b7c19e800d040e037422f8157154502fe05f8010819b2ae400c40bf8666301202cc595017d006601c801900b230b44214059807217cc01c8c2d0032016478487271852222202cc059007230b400c80cd102e29f447140cd807230b400c872680b300e42f78c2d0032239439480591e1230a44454059868e00e42f78019185a1ca402c8818817f265c2ee4037800623b200cc01900720b8c78486fb0bde00dc05f8bcf118a03341cd814b18720cc459e8d9d00fa1a940b18cec819b234405d88b8817f00e400c82e30bde02fc06980d90df62de45e7865b019a03a405d88fe81d31cf461488a881b3034c05f801900720b8c5e786fb0725034e05f8019007200dc5bc82e30cb62444066c39b029630e41988d9d18d233b40de802b00e3175423a4037807200642ca845108c202fc23c8037025a38ba01bc4ab0cb63bf417186fb052a2de45e784c3034618e40e88d9d06622cf43358ced00e2108c20e80130b06308c4a88a27147628dc29083d1006d02fe08e8019817e00641c780d901a62b0437682951026052c31c808715821bdc66189a90cc2033440440d9817e1fcc00c80d9017e330c3308a7f180220aa06cc0bf0ded034e0018800817f0d3400c870b00b2212a05cc00310b502d62ca8407081211ac6cf408f8006219200cc0390be6231401c85f3104a00e42f9808f017200e405a86fb052a02fc61c889b09d2006205fc6fb1136244410b8595167d02d6255835f15820744096891108a238ba047c0390be61cda02fc0031245016625d8cfa8083000c424403d80061c2201cc00310f100d6001887a8033157c680899880070064001879b00b21a740af401980322152019cbc910b9006601c8041017e00cc01a84b500be135c34086830d7e1874558803d01de)))) (q (q (ReplayFast.packedGroup 6 0xbdc21b811302c20b542b5808700be0cfc07980f78f7237a43cc40f3955a071a055c0ab138903be35387de80b7016c43740db804e067a06cc8630f5a04dc42740d5837a067c3b140b1836a02c2025c04b07f221ba063c40f148900f60d1803c80a3014417e40bf92e202fc4b7822b12fd02fe114822d144501661fb805910dd02e600a8975081625da05bc2b310dd02d61d2886e816304a43b140a5935e102c4d5400d97d630b400640a18436039a047c44d011d026604c87628127018408840599b8e01640498954811b0344046409980f2067a03fc80310fa01fc438409797421b0a047c09700da051c08c408d8896045a02fc55f108100f604c808d0f9d000628f8000806f311c01b8181037606dc01080d51a8e02dc66b80db1576073c6fa8e3a806f327468f8df5060e0c7419181810992173c5aa8baf1d4e073c01e808f017202fc01b805f01de369454e80fc812f01b4226811a81270f4c4ac405987be0c7a02bc49d175101061988d2c806b1424097403182062ddc76f853a802b2924525840d12f1000e01c8003021e040c7508109051219f42f78dbb16660ec4208400381261d8c00185ef00060b742258097002a0a2401885d907f6317c594815d176900c6144800308960b7402c80410982159424e8015012e00c4096809d051a09ec025803500ae3a8c3d787fb10c202261b48d0e80af0a34049856502b60d6c144852b085e18142be81130aa6028c41e80b11592122c2df838c806b112c16e867d165204046dd84108007010402c812d012e024c144828d00ae0c1c0018035011e2a0c05f400380b20a341448041025a09ec6f6808f017e000c68740578bea132c02b4041851a2fac2fa809700b201041668bc309362fac0498289051a015e105805680832f0c24d809717d6024c144828d0082015c10585f480af03cc4fd4041814a016404e809719fe032c0898bc3093e126c24e81411abe2fac0498289051a02240638ee90bea010427c843b062e0832020c057084202841c280f713aa26244e5825d008102862e785ec8113016404e809719fe032c5e1849f093605040528d5f002a251c5f5835b01260a24029843b011237b478b8dbb04a1022609285cd062e02846384059812e0d6c5ee8129033e025c1ad8015012601641678089021a0c5c2d082db08ea0cdc6628c7f16a21aaa044c015059e02241ad80930b420b6c1508ac7033634cc540408986b631fc06783370226168466d40598252067c04b835b002a024c144828d00b208f411f823700ba07cc0f882c50112044c0678231024e0cf4179838d0336132c2aa85af1ace0b2c24340898896005414685d90bea37b42aa8c710112359c16582b280b3005414680b5089600c425785d90bea37b46388059011102d61ad809305120c5c2ea82db066e0a8c63f8d8518e2065c1e3839c812f0054049803917d61304225856500f2067c2ec85d5012e26d44d989af126e0f7c33d401581260a34224801500722fac26085650ec601e40cf83270bb237bc7438dc30252261c1798ad305e2090450a809712c6103c4d740158892024c1ad803917d613047188565093a1d8c00a82a1062e37bc0cf815b01b22cd405a82d5076608ec1fc8acf0b9a0c0205ac5d30e81005604980390ec638c424e84490bde0274144828d1a82052c08980cf01960e340b38015033e2b1400bc9fb0352271200ac3cb044a17642e785d507ee370c50c8cf1077e10bc63880b513620b1c66a84f502fa005c4e189c112ca271c4e48015137d005e4ed801713c105f649f89390a2e252a0b3ceb50475052e01c8e31089217bc1ad809d05120a340518239047a040430c867d16660f045938bfd107a0fe41c685d91a7a1aba094c9b1016b25240d289c4813f38c424e844d1db5024e01c8093029600e45f5817902ce0a340948855089a05f42ec8dc3016a245448887df104a12ec04f417d889a06f40dd812102c200bc69880b510cd04a60a58167064604a2026c4f9009a0fda0a5c28d10ce00e45f5817902ce0a2413d817f0296233c3f38367064606f40968d0e829700e40c2814b031205e40bf828902ce00e4018827b0a5205f47918826831300e45f587b6830b05fc01c8beb02ce0a2413d87b70eda14a4401817d868a05f20bfc03917d605e40b3828904f6033442a8df5068214a40bf882b0fce05f61cb865f0cc229ec30e844b02f905fe144827b02ce05e401c8beb019a37d442a886f0a5205fc225804b15e206f41838a9a82ff0a2413d816702f200e45f580cd1bea05fc5738a8508960f1c08e8bfd082105fe06684bf02fe17345ed848682ff21bc29482b315e206f41838855153621c20bec3691c1e070c043812d03b2044a0bcc17302ef12a401c417385ba00e20b3c03902060424087806d00ce01840b6854d0b3e059c55d84a908ae2fba0b3c103021e00e40b1828902ce019c0368109075e043c208416d893e14f20b5cbaf15fd059e6dd868e82c717bc01c415f9c4e19820aecb331a1a34545e686190b79055e616876282ab2ff43074153810a167a0a5c44b0295053e2258df50297136c16e41498896159205dc44b04a6033c63e86770175051e07f81d4827f2cdc13286b68277213c4318dc10f5904e62af88ae826b157c3e14133819a0c9a097c02f076904a604e85ff0892398c09e814d078208cc63741258566) (ReplayFast.packedGroup 6 0x12c5eb83ae81c300c401c8763089a01b406d80e1074e0c1c019832302660362070c0d70072113403680df126a036a06fc77f01ca036e2ec804a812b2bc404a40c781ae000c13d80c1020e022409a409592b629540888a5e806300e43b18031012a027e036809e812b02e401c8163006602ec069816d012a034465581130ad6021c00180d704f6017c063862f068e253c07b40c781ae00cc00187f910d2010c6f44095807205b401980030206042403380611d863a842cf8e5b04d2098c06381b680631d8c06b8003006204240dd80950173305401c40318ec602e40368030818f206c1b08122806300e401882dc81731d8c01980390176035c0dd80d50efe048434280b88127044c0498e288173112c08940838376035402581210105005600a80c70171035e0198ab90175034e2258038818300cc001855f113502ae28a8e8d0235029e07f80da814313740b08a12810302040508a0302022832050c3d9024a27f2040ca0913fe0434508402981a600a202ec447007100a601c80dd001e00a4071827b0982030410d80df010215cc02e83bd08b23b146e180a7174e2e546ca405d801e0172040c0e30052003c13d80dd0182086c06f8c0701022e54050805d90ea066c02e40a189820ef40708ed08103003c0148b510c4e21d402ec80319ee1d8a007c0dd04f6003c05080c0801f020405580d701e200a4007805c8103034c01c84c1010200a4070887501e2052a070c5b1077a370c762857314cd01ae15c89bc801f01ac007886a81a700e42238028815700e40148447010203c4095868f0bd60172040c03901e200a4223808100ae2d2402e40818d32037202ec14b10e900a6014805d00ff1d8c02d894880bb038c03b8029810200a413d807f01da017455a8ce300b1017613d8029010200cc060807f01da02ac06e821b04e20cdc198824901a6017402540d380660374060821b04f600a4040807f01da02ac1388c5f01a50176327805d1c92054419182d6815710bc02c860f0ce101fe01980dd0182020401480f101c609ec00680e901c201fc1368afc80ff09ec07180c101ba03a4070821b078614b46ba835b1a22332c61280e7004a09340558aef08ea176c2d2807f10a903a67008d4b08360932040c27b005200cc04080e901820374075814102b5038610d827304e2332c070414184363a24307867104e609c427280e081d300a407440eb88460502040c27b0102030406e85090436195c198841b0d2e33a2040c27b15a209340604029807200cc01f80e301d62c740158081084600a4056cc5f02b500a6078803301d602040718039007e35e413d80ad084a108c58e802b0052051c2a58ce3016d020607580e3007200cc01f80f11af209ec05680a90102039c58e802b0052051c0258ce30096317c078827b04960cc443e8a791005052e43e885d1aaa200a0a3c01f1a2103ae01c8033007e038c075801f015201ca0a0cab5084209ca00cc01910e903c60198ab901b903a64a480f112d903761cf886681830a9c43340ab955e185c12640938a5610bc1e4807b9c42044a038c8730f7203e443b404386a60d443d2401387023a3a006c325001300e40d781b10bb202ac00484c3159203040f28043199634441988339070e009400f80bb02b600dc21182490792159c20840098156002401283af007206bc0d882c300f6024a004c1b100e2004c0068039035e06c400483070baa173c2f784130f3e2084416882901ba05ac22580910de9002605585d902b6012401c81b108f21304509816108321374225800902cd02ae0d7803900d606c40a38039036217540d7815510ea173c05583e508ea004c4d88a171402118c3fe401382960574009807b035e024e43a85cf015501ee01280390092123c5eb8072802705740a5800d007201ec0ad80130092181437084c102da03a421b407b82ba06bc54685d10281004e0ae814b001a00e40d784c10026112c04980cd0aca04ea009c15b10ea284c0b08423009201cc0098b53143219fc4e2899113c225b40b7817100f618ec5ac41678baa11d46c184a682b7056c509416194020f64507415d807206bc0ae85cf02d6112c385415d835e00e40d882c306460034183813b06d23a743db415b94160434500414b801a052c43a816302b61fbc6aa831d10b9056e0ad836900da1c2c1838e9c82b7052c0b188751232355418e88f4829700e40d7814a82ab12fc4078d2107ce015a0a5ced71c6104ae71884470869042e26082d2820b181408240d981b2213c42c8c0f10c504160628ea081370d6c127409380c201b422582dd00ae28c42cf80c509a9003601c800d036212ac0e883330c72042c04d80570125003601c81b10c72007c00681af0032367443a8073101e0f9c72b40c18986079419b8ac900ce041406080570255051e26181e5066e38c46fb8d68828302ac43a413787ba21ba097c44110dd04a61eb886e824f0f54437412587a621ba088c3d110dd04361e7886e82030f344374031821e00c207ec00302a900fe071803e81f7289415840f38a0603ea05dc29100060a5a047c5f30a82150c2e685d300da17640dd8e630242023c00184e905222ae4226805700da2bfc04f82231a660aa40d0402f889a01b40dd8e63024204b4047800302da17bc02c83f900a60ecc017846d00220ed42ed8485032213040628c150176)) (q (ReplayFast.packedGroup 6 0x1a5c1d14009802600244a9810112a900560018a8d13060462005c17701c1002600981271d4a2932003c0070016002429b807a8013001c012800900160582003c0250012002c0668061000e0054528807b01090056012800900160334030801507d202144ff4015819a009400480570029001e06680250012002c02b800700f60fa400ac5cd090d001e012800900160334061806100e6309401180290142042c01a80cd00c2001c6de803700360034292803302c6174c0428545002a276416c804504f6023c15f806a808b183c13b80508053015c06684870b9a056a012c00b008a01240328f1d02b500260068025004206dc5058481090a033405b8008804b002c066806100e60fbc03d401d8dfe217c3fb885900523c1a00dc0cd00c205dc07284530906144c088809300e5002e0668061001603942418b9a80170ecc06680611b96275c00580cd00c2372c00689f6801703340308dcb004a068c00589bb035a24a44e7805707d62e6c28a8a87008e25f4530801b1459002e06680611b9603cc52e8025001a04b400e8ba30c621a542704007800e002a05ac3450a31023e37e87f510ae3c1c427403581ca023c01a8057019a02d40258061035a1224024807b1849006e00d820081b71c2c43387b701e234ba05ac5cd020e023c0d680e5006a34c462f408f816a174c07280db011e038403d80a0816b02d406d800d036e039404780cd00c2015c17582d90242008c2ed848518d5048606685cd0a0a121a05ac0db019a015c05a85cd090e0fa462f40b581ca038406d808f0142036c00681b701ca023c1f884850bb602d420240db81ca036c56a8dc30bb206f206dc0db037901f63bc807d02310476001829882270324030403993b204045104009801200e2050c0a10071044629c8038821f11cc01c408d811a00e2086cb2b0071042e72b803882132c3c01c410782d600e2082cecf0071015e02b803882073a8401c403f807e00e207ec5b3007103e60fe803881ef3a8c01c40ed97d600e2074c68f0071039e33e803881cb2d1c01c40e195fe00e206fcb1f0071035e2b28038819b12fc01c40c9898200e2063c4c30071030e26f803880db137401c4067895600e2030c03900c201b40018a0b01a6159450780ab02022802030c0390186112c02b816d151a2d1c036814f0a4a019c2fb8061023a173431b85d30a8a17bc2cf848b01fa03140b281ad1c3a104c2b58a150ffa2d2c09c40c3807201b400180d30aca137c05580a08183052401c40b788322d8205ac4ff0a0e176a03dc07b0071027e7188038812b000c08c402b800600940154093835a3682047c5090d3d022e1d9824d0a121a5a044c61118e90216097870a805700ac08d400b801601ca041c37701f101ee0958ddf0b65014605a883e8087299452a810114bd00f6001811a8063107c4ae402f929228040888a0a8027293c4ab811114b5002626e84a68007000c0098874800700cc0048003113602e470487de801300e460a834701ae058c01c827b005e002425480310a32084c3304031906a057c6c34009805e000c00480d704f6382440488a702620222017c003068e035c13d87a50f42302c28c4013805e00e400981090d2201ec001827e802700e4018844d000600bc004801302d211e40d180d7007a01444c38c7100860fcc02c850317560ed42d082d90d12044a021c47901ae00bc009800902d200e4018844d007a010c028407b8026002400180c1026a320c420825f0c51014600184e912ce274420789d2807b002406b803d138a010e0d18c7100a62cd40cf403d8072113400481a301ae000c1f980590a0600ac5d585d30bb20ed416c8bcb028a27147108198806300bc004801302d211e40d180d7007a034c02c8031033631c415080431372067c2e985cd166a2d7c028404388f200240098169007a034c02c80d7034600c44c385f7000613a4208403d8072112c01e804b0a4a25744e689d11d4a24ea01ec0e5007100c64e789d1024e24ea017c0b904f6000c01980090026010c0bc80310f5a00cc004803d02d212ec01c8b5b19220ddc30f802f0cea050c2f789128063320c3c88629061e18743d48c9310a500be019816311c9004e06b8802800b00141e4400980721d8c0048013089600e40b6802f017200cc001831d01760d84018807b0206030c0648deb010501ee1c081131d8604fc2cf4031807204245be8082805f02e4019802f021214fc0668866805f00cc06980bb070200e40b6831d0b9a098435b8c6d0206054a009c0090ec6004c030810f0212040c01c800300ae05b4017859f027a022a017c315054202147618339066a07e40d68d6280271d8c00483150072055c0dd80d51516061c0c1813d0026099c017803117261a3a018c14d025a000c02c84e9018e0254755807a805f035409680030072113408284e9018e0252009c315007206ec0c180d5027a061c5458033005e11347028105016e173400980ba805f0c5401c81bb0306035409e816d02160c5401c81bb01aa05340c38a8b006201ec1f1802e80f700e40478e86806319fc01c800300620f2426080930a5e03140c983008063013c03d4009807230543b180df0012027c01c400981be00c43b185d9007200cc05d800908962d1c025851518d9037e01880390ec6038422580de81cb2f5c1d640df8072035c00680df0bb2) (q (ReplayFast.packedGroup 6 0x233c76587e6801f000455c8d7f01f6019c06d400b80da283a004c001013e02140b180330012002c0078011002e004c00a863e802f213400140158192000c0098363051607a40f34013800634bc3f74011801200cc0b1809f0016003c3db800780060dac0038d2e801f000c3ef8919001e075c006cb410019003e4128007000603240008d6b0c361afc04880851e020224059805b03ce1d8c1c180370179002e0b1803304aa2ae400587df001b000c68e8d6b123220942ac855d0c36189425e83770d7e1af42f485e701ea2ada005cab9013e058c3db880300060004695861d0cc2186c0488005006602d413d887d043236c400e4009813e000c0048015000601fc004c033007d00162ec8005001200ea003c0dd000500160028001002a38dc4a440058002001c00680190bb2001405483c909ce2c9402240058016001c0068323063a176402280010c9e108401984230cfe003c075811d004201041f0841b0009003e01980bb0006003c4f6400b8bb2001c004800b009500260068014800f00242e785d9000201b41db8007078a01140188dab002d00260008085141d000e385800181a6032406b8013000200ac56940018022000406981630006032403d810500121d8c06b801e80070324069801309d202745df8001013e041406b800300c600242e985d900463b14594854f07d2046c04c8245048e028c5af883c8027000406980c9020a015c0b1803300121d8c06b800300c6004401380130232046c1358e87018a034402685cd0ba61764012809904220c046608cf1015e0e3478f4013804e000400d80230026377c2bc8a150002034c06480d7020a00bc0018063005213da017c00901a601e430380a48053182402f401b804e040c07f801a8027034c0008027019204140b1803301ae000c008856b004601ec6ef8117010e00243b1801310cd009e06981630002032406b802b076a009c1f280e7021a0344599402780121d8c06980c9020a0044000802b01ae0ed42818dc302c6007a00dc0d30821004607b80d302c6004424f8ab9018e36ec599801b019e10cc58683b11096009c01480030ea62852014c0d3000627aa013c0d3004e09644c68a150816263a013c9e313be102c4ee402581a6000c08c80a70235004606980de801300cc00180d3022600043bc8025023201f4004805919ce013c00880b906460c742e78027026605ec08340278066009418e832302f202e418380d8804b000c03780008047008c02f80230ac62852004c0090006176403740238012034c0018023004a16a40144013804e18fc6bd8803002601c2013c7a10fde2d2c0b487b2804b318c004816301a6000c1f4811300d2009427680e6804b148c12680271b6600942be4023801205dc017802307da00d2011c00901a6148c631802f00720fcc1d48543000617342e985d9021e01bc01e82a5028a13cc2a8821f00462ff406980cb021100f6087817701da056415584f30192313201cc17700120f8c01ac5d308dd00be06980568047034c0018023049a026c217864f07e500a6069800307e63b64051808a804f093455081fa804b087c04d400b80160eb2011c0030229008614c8ec10175007e401887110fa1edc04188748037000c07c401795e202c200ac00100ed004e1a98b4b183e069c04b400181920004069800301ae02aa004c00916ae0002004c00101a600f40b981770a29000606980030036015c0008009023200f400a80cd0b9a1764245802701a90006009811301a6006c00b80030046045c00a8505003e174c23c899316da17342ec89a3132a2694000899a8027034c07f80130821006e0508172802f034c00d81ff004200940408049022602cc10a80168043008405980290206318c2058a14805300a4012802f151a11e4572801b143e174c2e685d914ae29640008a46805f02cc06980e6805302cc06985250d81009605980248037006c010c0d3141d006e01083d91426006c059802501a6149408989e116da18dc00f8410804b034c04a4021803602cc0698003145604642998055000628d407181130042294c4b98a1f00ea18d400f8255050a25ea010c11300062db4570801f0119006e06980810012044c01480211456149c5b68637003e010c207801a804300a406980090226000c0408101145a2d342938b6d0a8a18dc00f80210a02183c05f80248053034c0048113000602045278a2f169a149c5b680390a8a18dc00f8021045e1404307802588ea0142011c99d133e04044d0401b930225ec080897c802f034c00180230036009400b83d9005100960018a4307b228d200bc02514a5004e00b80130a1e02b2009c013002e106c1db8303000f001c03b4017806a03545e0801718be012a00bc03501aa2f0420d806d005e00c40dd80170ec500d62ec80350096002c56a40358bb2106c036803b006a2f04022c949142604dc500403b942625240948a0a806b00c4058401381a6011400980c9008e05cc05080570b9a122c00a401382c6106c022804712ba05cc05085d909fe00d40688012806b106c001817302ea14ec27480c90182257401a8763090a014c053811b0076379c62f85da808b011c0228080808f00ac355404598c6043201dc6e500e900960128a2a80531034529402587b2146c01d899c804726045318a3d13423194517401b92f60f644c240138ac2) (ReplayFast.packedGroup 3 0x19800902c6019c0028007000221f402e80670f6e000c1b58d2b0c3629ec35f800d10ea12e42f4856b01d202cc339880280030004005400d8006032424e8d2b0c36326c401400780061f7c48c800d10490016001800102ee12740338ab9001e1d8c00880050fbe2464462813b1ad6382409883750c36226c68186bf0b1600b447a847f10ea001c005c0850015001e07e8d49169100160018ab90022003c3b1849d00ce001c07787ef0f9625ac614811f0b161e9442a802d10ba11fc1868875002600142e78b48802702ec4f2400780063b2c00388d68023000c0bb80671222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19954 : (runProg 6 (evenMask 217) (s19954,get4 s19954 0) p19954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u38 := (R (R (R (R (R Z5386 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s19954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5203 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u109 (R u103 Z1911 103) 109),Z3337⟩,⟨⟨(R u65 Z232 65),(R (R Z5427 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1209,Z2230,Z3758⟩,⟨⟨Z382,Z5692,Z382,Z382⟩,Z1410,(R u113 Z2550 113),(R (R Z4788 u20 20) u84 84)⟩,⟨⟨Z545,(R (R Z7009 u44 44) u108 108),Z545,Z545⟩,(R u93 Z1590 93),(R u49 Z2902 49),(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5261,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z7532 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u103 Z2009 103),Z3455⟩,⟨⟨Z284,Z5467,Z284,Z284⟩,(R u93 Z1281 93),(R u109 Z2318 109),Z3850⟩,⟨⟨(R u65 Z434 65),Z5842,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 Z1452 124),(R u49 Z2591 49),Z4825⟩,⟨⟨Z564,(R (R Z7145 u44 44) u108 108),Z564,Z564⟩,(R Z1653 u80 80),(R u124 Z2988 124),(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,Z7665,Z1135,Z1135⟩,(R u38 Z2043 38),Z3528⟩,⟨⟨Z328,Z5535,Z328,Z328⟩,Z1328,(R u109 (R u103 Z2410 103) 109),Z3881⟩,⟨⟨Z491,(R (R Z6781 u16 16) u80 80),Z491,Z491⟩,(R u29 Z1501 29),(R u124 Z2662 124),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R (R Z7294 u16 16) u80 80),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,(R u103 Z1798 103),Z3038,Z5096⟩⟩,⟨⟨⟨Z172,(R (R Z5363 u20 20) u84 84),Z172,Z172⟩,⟨Z1175,(R (R Z7779 u44 44) u108 108),Z1175,Z1175⟩,Z2136,Z3615⟩,⟨⟨Z347,Z5602,Z347,Z347⟩,Z1363,(R u49 Z2490 49),Z4755⟩,⟨⟨Z510,Z6893,Z510,Z510⟩,(R Z1552 u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4947 u20 20) u84 84)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1845,(R u62 (R (R Z3183 u46 46) u61 61) 62),Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5218 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R (R Z7453 u16 16) u80 80),Z980,Z980⟩,(R u38 Z1934 38),Z3359⟩,⟨⟨Z249,(R (R Z5439 u56 56) u120 120),Z249,Z249⟩,Z1230,(R Z2237 u108 108),Z3763⟩,⟨⟨Z391,Z5710,Z391,Z391⟩,Z1414,(R u113 Z2554 113),(R (R Z4794 u20 20) u84 84)⟩,⟨⟨Z550,(R (R Z7061 u44 44) u108 108),Z550,Z550⟩,(R u93 Z1594 93),(R Z2942 u125 125),Z5005⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z7581 u44 44) u108 108),Z1107,Z1107⟩,(R u103 Z2016 103),Z3462⟩,⟨⟨(R Z295 u102 102),Z5493,(R Z295 u102 102),(R Z295 u102 102)⟩,(R u93 Z1293 93),(R u109 Z2356 109),Z3857⟩,⟨⟨(R u65 Z452 65),Z6713,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1468 29),(R u113 Z2612 113),Z4837⟩,⟨⟨Z573,(R (R Z7190 u16 16) u80 80),Z573,Z573⟩,Z1753,(R Z3022 u60 60),(R (R Z5075 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5335 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z7692,Z1142,Z1142⟩,(R u103 Z2063 103),Z3555⟩,⟨⟨Z332,Z5545,Z332,Z332⟩,Z1341,(R u109 Z2421 109),Z3885⟩,⟨⟨Z497,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z497,Z497⟩,(R u29 Z1505 29),(R u49 Z2688 49),Z4914⟩,⟨⟨Z714,(R (R Z7303 u16 16) u80 80),Z714,Z714⟩,(R Z1815 u97 97),(R u128 (R u124 Z3079 124) 128),Z5109⟩⟩,⟨⟨⟨Z180,(R (R Z5372 u20 20) u84 84),Z180,Z180⟩,Z1183,(R (R Z2159 u44 44) u46 46),Z3620⟩,⟨⟨Z357,(R (R Z5634 u56 56) u120 120),Z357,Z357⟩,Z1376,(R u113 Z2507 113),Z4767⟩,⟨⟨Z519,(R (R Z6934 u16 16) u80 80),Z519,Z519⟩,(R u29 Z1556 29),(R (R (R Z2786 u102 102) u120 120) u126 126),Z4955⟩,⟨⟨(R Z776 u77 77),(R (R Z7425 u16 16) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1854,(R (R Z3235 u61 61) u64 64),Z5177⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5230,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z7462 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u38 Z1943 38),Z3393⟩,⟨⟨(R u38 Z262 38),Z5448,(R u38 Z262 38),(R u38 Z262 38)⟩,(R (R Z1249 u84 84) u120 120),Z2241,Z3774⟩,⟨⟨(R Z400 u80 80),(R (R Z5734 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1437 u20 20) u60 60),(R u113 Z2558 113),Z4800⟩,⟨⟨Z556,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z556,Z556⟩,(R Z1627 u16 16),(R u62 Z2963 62),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5299 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,(R (R Z7614 u44 44) u108 108),Z1116,Z1116⟩,(R u103 Z2024 103),Z3467⟩,⟨⟨(R Z299 u102 102),Z5509,(R Z299 u102 102),(R Z299 u102 102)⟩,Z1311,Z2382,Z3873⟩,⟨⟨Z472,(R (R Z6733 u16 16) u80 80),Z472,Z472⟩,(R u93 Z1484 93),(R u113 Z2616 113),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨Z605,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z605,Z605⟩,(R (R Z1761 u97 97) u102 102),(R u124 Z3028 124),(R (R Z5081 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5342 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z7742,Z1146,Z1146⟩,(R u45 Z2084 45),Z3575⟩,⟨⟨(R u103 Z336 103),Z5571,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1350,Z2435,Z4736⟩,⟨⟨Z501,Z6826,Z501,Z501⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2719 113),(R (R Z4921 u20 20) u84 84)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z7370 u44 44) u108 108),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1822,(R u124 Z3087 124),(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),Z189,Z189⟩,Z1196,(R Z2184 u108 108),Z3675⟩,⟨⟨Z365,Z5656,Z365,Z365⟩,Z1389,(R u113 Z2515 113),Z4772⟩,⟨⟨Z530,Z6973,Z530,Z530⟩,(R u29 Z1566 29),Z2828,Z4966⟩,⟨⟨Z926,(R (R Z7429 u16 16) u80 80),Z926,Z926⟩,(R Z1865 u108 108),(R u128 (R u124 Z3297 124) 128),(R (R Z5193 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1065 u17 17),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R u103 Z2004 103),Z3424⟩,⟨⟨(R u38 Z267 38),Z5458,(R u38 Z267 38),(R u38 Z267 38)⟩,(R (R Z1253 u84 84) u120 120),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3820⟩,⟨⟨(R Z404 u80 80),(R (R Z5749 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1445,(R u49 Z2578 49),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z560,Z7113,Z560,Z560⟩,(R (R Z1631 u16 16) u64 64),(R u124 Z2976 124),(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5314 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,Z7655,Z1124,Z1124⟩,(R u103 Z2028 103),Z3501⟩,⟨⟨Z308,Z5525,Z308,Z308⟩,Z1321,(R u45 Z2394 45),Z3877⟩,⟨⟨Z483,(R (R Z6764 u16 16) u80 80),Z483,Z483⟩,(R u93 Z1490 93),(R (R Z2651 u20 20) u56 56),Z4858⟩,⟨⟨(R Z615 u108 108),Z7240,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1786 u33 33) u39 39),(R u124 Z3032 124),(R (R Z5087 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5352 u20 20) u84 84),Z141,Z141⟩,⟨Z1154,(R (R Z7752 u44 44) u108 108),Z1154,Z1154⟩,(R u109 Z2121 109),Z3595⟩,⟨⟨Z343,(R (R Z5594 u56 56) u120 120),Z343,Z343⟩,Z1357,(R (R (R Z2459 u16 16) u46 46) u64 64),Z4744⟩,⟨⟨Z506,(R (R Z6863 u44 44) u108 108),Z506,Z506⟩,(R u93 Z1529 93),(R u62 (R u38 Z2742 38) 62),(R (R Z4933 u56 56) u120 120)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z7403 u16 16) u80 80),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z1830,(R u128 (R u124 Z3096 124) 128),Z5137⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,Z1200,Z2189,Z3722⟩,⟨⟨(R Z377 u16 16),(R (R Z5668 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1406,(R u49 Z2526 49),Z4783⟩,⟨⟨Z541,Z6987,Z541,Z541⟩,(R u93 Z1580 93),(R u103 Z2832 103),Z4972⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z7436 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R Z1870 u108 108),Z3323,(R (R Z5197 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z7447 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u109 (R u103 Z1912 103) 109),Z3339⟩,⟨⟨(R u65 Z233 65),Z5430,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2231,Z3759⟩,⟨⟨Z385,Z5693,Z385,Z385⟩,Z1411,(R u113 Z2551 113),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z546,Z7011,Z546,Z546⟩,(R u93 Z1591 93),(R u113 Z2927 113),Z4991⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5262,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z7534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u103 Z2010 103),Z3456⟩,⟨⟨Z285,(R (R Z5469 u56 56) u120 120),Z285,Z285⟩,(R u93 Z1286 93),(R u109 Z2319 109),Z3852⟩,⟨⟨(R u65 Z440 65),(R (R Z5843 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 Z1455 124),(R u113 Z2602 113),Z4827⟩,⟨⟨Z565,(R (R Z7155 u44 44) u108 108),Z565,Z565⟩,Z1712,(R Z2997 u126 126),Z5072⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5327 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R (R Z7667 u44 44) u108 108),Z1137,Z1137⟩,(R u38 Z2045 38),Z3531⟩,⟨⟨Z329,Z5536,Z329,Z329⟩,Z1330,(R u109 Z2412 109),Z3882⟩,⟨⟨Z492,(R (R Z6783 u16 16) u80 80),Z492,Z492⟩,(R u29 Z1502 29),(R u124 Z2668 124),Z4906⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z7299 u16 16) u80 80),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,Z1800,Z3043,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨Z174,(R (R Z5366 u20 20) u84 84),Z174,Z174⟩,⟨Z1178,(R (R Z7797 u44 44) u108 108),Z1178,Z1178⟩,Z2156,Z3616⟩,⟨⟨Z353,(R (R Z5604 u56 56) u120 120),Z353,Z353⟩,Z1368,(R u49 Z2496 49),Z4757⟩,⟨⟨Z511,(R (R Z6902 u16 16) u80 80),Z511,Z511⟩,Z1553,(R (R Z2782 u120 120) u126 126),(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7418 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1847,Z3211,(R (R Z5153 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5221,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u38 Z1936 38),Z3385⟩,⟨⟨(R u38 Z256 38),Z5442,(R u38 Z256 38),(R u38 Z256 38)⟩,Z1235,(R Z2238 u108 108),Z3764⟩,⟨⟨Z392,Z5711,Z392,Z392⟩,Z1416,(R u113 Z2555 113),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨Z551,(R (R Z7070 u16 16) u80 80),Z551,Z551⟩,(R u93 Z1595 93),Z2946,(R (R Z5008 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5294 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z7590 u44 44) u108 108),Z1108,Z1108⟩,(R u103 Z2019 103),Z3463⟩,⟨⟨(R Z296 u102 102),(R (R Z5495 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u93 Z1299 93),(R u109 Z2359 109),Z3861⟩,⟨⟨(R Z455 u77 77),(R (R Z6716 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1473 29),(R u113 Z2613 113),Z4838⟩,⟨⟨Z579,(R (R Z7192 u16 16) u80 80),Z579,Z579⟩,Z1754,(R Z3023 u60 60),(R (R Z5076 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z7707,Z1143,Z1143⟩,(R u103 Z2065 103),Z3559⟩,⟨⟨(R u103 Z333 103),(R (R Z5547 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1344,(R u109 (R u103 Z2422 103) 109),Z3886⟩,⟨⟨Z498,(R (R Z6787 u16 16) u80 80),Z498,Z498⟩,(R u29 Z1506 29),(R u113 Z2708 113),Z4915⟩,⟨⟨Z715,(R (R Z7325 u44 44) u108 108),Z715,Z715⟩,Z1818,(R u124 Z3082 124),(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R Z5375 u20 20) u84 84),Z182,Z182⟩,Z1193,(R Z2161 u46 46),Z3642⟩,⟨⟨Z359,(R (R Z5639 u56 56) u120 120),Z359,Z359⟩,Z1380,(R u113 Z2508 113),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z522,(R (R Z6938 u16 16) u80 80),Z522,Z522⟩,(R u29 Z1557 29),Z2787,Z4960⟩,⟨⟨Z883,(R (R Z7426 u16 16) u80 80),Z883,Z883⟩,Z1857,(R u128 Z3242 128),(R (R Z5179 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5231 u56 56) u120 120),Z35,Z35⟩,⟨(R Z988 u81 81),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R u38 Z1946 38) u46 46),Z3395⟩,⟨⟨(R u38 Z263 38),(R (R Z5450 u56 56) u120 120),(R u38 Z263 38),(R u38 Z263 38)⟩,(R (R Z1250 u84 84) u120 120),(R u45 Z2302 45),Z3793⟩,⟨⟨(R Z401 u80 80),Z5737,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1440,Z2574,Z4801⟩,⟨⟨Z557,(R (R Z7088 u44 44) u108 108),Z557,Z557⟩,(R Z1628 u64 64),(R u62 Z2964 62),Z5042⟩⟩,⟨⟨⟨Z87,Z5302,Z87,Z87⟩,⟨Z1119,Z7635,Z1119,Z1119⟩,(R u103 Z2025 103),Z3488⟩,⟨⟨Z300,(R (R Z5517 u56 56) u120 120),Z300,Z300⟩,Z1315,(R u45 Z2383 45),Z3874⟩,⟨⟨Z475,Z6736,Z475,Z475⟩,(R u93 Z1485 93),(R u113 Z2617 113),Z4848⟩,⟨⟨(R Z612 u80 80),(R (R Z7196 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1762 u97 97),(R u124 Z3029 124),(R (R Z5082 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5345 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,(R (R Z7748 u44 44) u108 108),Z1147,Z1147⟩,(R u109 Z2110 109),Z3582⟩,⟨⟨Z340,(R (R Z5573 u56 56) u120 120),Z340,Z340⟩,Z1354,(R (R (R Z2456 u44 44) u46 46) u64 64),Z4738⟩,⟨⟨Z502,(R (R Z6841 u44 44) u108 108),Z502,Z502⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2720 113),Z4923⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7378 u44 44) u108 108),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1824,(R u128 (R u124 Z3089 124) 128),Z5127⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5402 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1197,(R Z2185 u108 108),Z3677⟩,⟨⟨Z366,Z5657,Z366,Z366⟩,Z1392,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4773⟩,⟨⟨Z531,Z6974,Z531,Z531⟩,(R u29 Z1567 29),(R u103 Z2829 103),Z4967⟩,⟨⟨Z927,(R (R Z7430 u16 16) u80 80),Z927,Z927⟩,(R Z1866 u108 108),(R u128 (R u124 Z3309 124) 128),(R (R Z5194 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5253,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z7503,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 Z2006 103),Z3451⟩,⟨⟨Z275,(R (R Z5460 u56 56) u120 120),Z275,Z275⟩,Z1254,(R u109 Z2313 109),Z3823⟩,⟨⟨(R Z405 u80 80),(R (R Z5770 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u124 Z1446 124),(R u49 Z2579 49),Z4812⟩,⟨⟨Z561,(R (R Z7121 u44 44) u108 108),Z561,Z561⟩,(R (R Z1632 u16 16) u64 64),Z2982,Z5058⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5315 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,Z7657,Z1132,Z1132⟩,(R u103 Z2029 103),Z3505⟩,⟨⟨Z314,Z5526,Z314,Z314⟩,Z1322,(R u45 Z2395 45),Z3878⟩,⟨⟨Z486,(R (R Z6772 u44 44) u108 108),Z486,Z486⟩,(R u93 Z1493 93),(R (R Z2652 u20 20) u60 60),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7258 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R (R Z1788 u33 33) u39 39),(R u124 Z3033 124),Z5088⟩⟩,⟨⟨⟨Z159,(R (R Z5358 u20 20) u84 84),Z159,Z159⟩,⟨Z1158,(R (R Z7769 u44 44) u108 108),Z1158,Z1158⟩,(R u109 Z2122 109),Z3596⟩,⟨⟨(R u103 Z344 103),Z5597,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1358,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z507,(R (R Z6864 u44 44) u108 108),Z507,Z507⟩,(R u93 Z1531 93),(R u62 Z2743 62),(R (R Z4938 u20 20) u84 84)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1831,(R u124 (R Z3102 u108 108) 124),Z5141⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5411 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1201,Z2205,Z3733⟩,⟨⟨(R Z378 u16 16),Z5671,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1407,(R u49 Z2527 49),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z542,(R (R Z6994 u44 44) u108 108),Z542,Z542⟩,(R u93 Z1581 93),(R u103 Z2833 103),(R (R Z4975 u56 56) u120 120)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1871,Z3325,(R (R Z5198 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5207 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z962 u17 17),(R (R Z7448 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u38 Z1925 38),Z3351⟩,⟨⟨(R Z244 u77 77),Z5432,(R Z244 u77 77),(R Z244 u77 77)⟩,(R (R Z1224 u20 20) u56 56),Z2235,Z3761⟩,⟨⟨Z386,(R (R Z5694 u56 56) u120 120),Z386,Z386⟩,Z1412,(R u113 Z2552 113),(R (R Z4792 u20 20) u84 84)⟩,⟨⟨Z547,(R (R Z7016 u44 44) u108 108),Z547,Z547⟩,(R u93 Z1592 93),(R u113 Z2934 113),Z4997⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5264 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z7571 u44 44) u108 108),Z1095,Z1095⟩,(R u103 Z2013 103),Z3458⟩,⟨⟨Z287,Z5488,Z287,Z287⟩,(R u93 Z1287 93),(R u109 Z2322 109),Z3854⟩,⟨⟨(R u65 Z446 65),(R (R Z5849 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u124 Z1458 124),(R u113 Z2604 113),Z4831⟩,⟨⟨Z567,(R (R Z7156 u44 44) u108 108),Z567,Z567⟩,(R u38 Z1723 38),Z2999,(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5328 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z7689,Z1140,Z1140⟩,Z2048,Z3540⟩,⟨⟨(R u103 Z330 103),(R (R Z5538 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1335,(R u109 (R u103 Z2419 103) 109),Z3883⟩,⟨⟨Z495,(R (R Z6784 u16 16) u80 80),Z495,Z495⟩,(R u29 Z1503 29),(R (R Z2677 u84 84) u120 120),Z4909⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,(R u103 Z1808 103),Z3044,Z5101⟩⟩,⟨⟨⟨Z176,(R (R Z5368 u20 20) u84 84),Z176,Z176⟩,⟨Z1179,(R (R Z7798 u44 44) u108 108),Z1179,Z1179⟩,(R (R Z2157 u44 44) u46 46),Z3618⟩,⟨⟨Z354,Z5607,Z354,Z354⟩,Z1369,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4761⟩,⟨⟨Z512,(R (R Z6917 u16 16) u80 80),Z512,Z512⟩,(R u29 Z1554 29),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z4951 u20 20) u84 84)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7423 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1848,(R (R Z3233 u61 61) u64 64),Z5172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5222,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z7455 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u38 Z1937 38),Z3388⟩,⟨⟨Z258,Z5443,Z258,Z258⟩,Z1241,(R Z2239 u108 108),Z3767⟩,⟨⟨Z395,(R (R Z5713 u56 56) u120 120),Z395,Z395⟩,Z1419,(R u113 Z2556 113),(R (R Z4798 u20 20) u84 84)⟩,⟨⟨Z554,(R (R Z7072 u16 16) u80 80),Z554,Z554⟩,Z1604,(R u62 Z2952 62),Z5011⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5297,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z7598 u44 44) u108 108),Z1111,Z1111⟩,(R u103 Z2021 103),Z3464⟩,⟨⟨(R Z297 u102 102),Z5498,(R Z297 u102 102),(R Z297 u102 102)⟩,(R Z1304 u81 81),(R u109 Z2362 109),Z3866⟩,⟨⟨Z459,Z6719,Z459,Z459⟩,(R u29 Z1474 29),(R u113 Z2614 113),Z4839⟩,⟨⟨Z593,(R (R Z7193 u16 16) u80 80),Z593,Z593⟩,(R (R Z1759 u97 97) u102 102),(R Z3024 u60 60),(R (R Z5077 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5339 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,(R (R Z7734 u44 44) u108 108),Z1144,Z1144⟩,Z2074,Z3560⟩,⟨⟨Z334,Z5566,Z334,Z334⟩,Z1347,(R u109 (R u103 Z2423 103) 109),Z4733⟩,⟨⟨Z499,(R (R Z6790 u16 16) u80 80),Z499,Z499⟩,(R u62 (R u29 Z1507 29) 62),(R u113 Z2713 113),(R (R Z4917 u56 56) u120 120)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7355 u44 44) u108 108),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1819,(R u128 (R u124 Z3083 124) 128),Z5114⟩⟩,⟨⟨⟨Z185,(R (R Z5377 u20 20) u84 84),Z185,Z185⟩,Z1194,Z2182,Z3649⟩,⟨⟨Z360,(R (R Z5643 u56 56) u120 120),Z360,Z360⟩,Z1382,(R u113 Z2511 113),Z4769⟩,⟨⟨Z524,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z524,Z524⟩,(R u29 Z1564 29),(R (R Z2810 u39 39) u56 56),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1860,(R Z3263 u125 125),Z5182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1042,Z1042⟩,(R (R u38 Z1948 38) u46 46),Z3399⟩,⟨⟨Z264,Z5453,Z264,Z264⟩,(R Z1251 u120 120),(R u45 Z2303 45),Z3794⟩,⟨⟨Z402,(R (R Z5739 u56 56) u120 120),Z402,Z402⟩,Z1442,(R u49 Z2576 49),Z4802⟩,⟨⟨Z558,(R (R Z7100 u44 44) u108 108),Z558,Z558⟩,(R (R Z1629 u16 16) u64 64),(R u62 Z2965 62),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5309 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,(R (R Z7645 u44 44) u108 108),Z1120,Z1120⟩,(R u103 Z2026 103),Z3489⟩,⟨⟨Z302,Z5521,Z302,Z302⟩,Z1316,(R u45 Z2385 45),Z3875⟩,⟨⟨Z477,Z6740,Z477,Z477⟩,(R u93 Z1486 93),Z2626,Z4852⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z7199 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R (R Z1763 u97 97) u102 102),(R u124 Z3030 124),(R (R Z5083 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z7749 u44 44) u108 108),Z1148,Z1148⟩,(R u109 Z2115 109),Z3589⟩,⟨⟨(R u103 Z341 103),Z5576,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1355,(R (R (R Z2457 u16 16) u44 44) u46 46),Z4739⟩,⟨⟨Z503,(R (R Z6849 u44 44) u108 108),Z503,Z503⟩,(R u93 Z1527 93),(R Z2731 u125 125),Z4926⟩,⟨⟨(R Z722 u77 77),(R (R Z7379 u44 44) u108 108),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1825,(R u128 (R u124 Z3091 124) 128),Z5131⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1198,(R Z2186 u108 108),Z3710⟩,⟨⟨Z369,(R (R Z5659 u56 56) u120 120),Z369,Z369⟩,Z1401,Z2522,Z4777⟩,⟨⟨Z536,Z6982,Z536,Z536⟩,(R u29 Z1568 29),(R u103 Z2830 103),Z4968⟩,⟨⟨Z929,(R (R Z7434 u16 16) u80 80),Z929,Z929⟩,(R Z1868 u108 108),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R Z5195 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5254 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z7515 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2007 103),Z3452⟩,⟨⟨Z276,Z5463,Z276,Z276⟩,(R u29 Z1255 29),(R u109 Z2314 109),Z3825⟩,⟨⟨(R u1 Z408 1),(R (R Z5785 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u124 Z1449 124),(R u49 Z2586 49),Z4819⟩,⟨⟨Z562,(R (R Z7130 u44 44) u108 108),Z562,Z562⟩,(R u128 Z1641 128),(R u124 Z2986 124),Z5061⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5316 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,(R (R Z7660 u44 44) u108 108),Z1133,Z1133⟩,Z2030,Z3506⟩,⟨⟨Z317,(R (R Z5528 u56 56) u120 120),Z317,Z317⟩,Z1323,(R u45 Z2398 45),Z3879⟩,⟨⟨Z488,(R (R Z6779 u16 16) u80 80),Z488,Z488⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R Z2653 u20 20) u56 56) u60 60),Z4888⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7269,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u103 Z1796 103),(R u124 Z3034 124),Z5090⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1167,(R (R Z7776 u44 44) u108 108),Z1167,Z1167⟩,(R u109 Z2128 109),Z3613⟩,⟨⟨(R u103 Z345 103),Z5598,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1359,(R u128 Z2475 128),Z4750⟩,⟨⟨Z508,(R (R Z6886 u16 16) u80 80),Z508,Z508⟩,(R u93 Z1532 93),(R u62 (R u38 Z2751 38) 62),(R (R Z4939 u20 20) u84 84)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7413 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1834,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z5142⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1203,Z2209,Z3735⟩,⟨⟨(R Z379 u16 16),Z5687,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1408,(R u49 Z2531 49),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨Z543,(R (R Z7002 u44 44) u108 108),Z543,Z543⟩,(R u93 Z1582 93),(R Z2835 u120 120),Z4978⟩,⟨⟨(R Z934 u81 81),(R (R Z7444 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u45 (R u38 Z1879 38) 45),Z3331,(R (R Z5201 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5208,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z7450 u16 16) u80 80),Z979,Z979⟩,(R u38 Z1931 38),Z3352⟩,⟨⟨Z247,Z5433,Z247,Z247⟩,Z1229,(R Z2236 u108 108),Z3762⟩,⟨⟨Z389,(R (R Z5704 u56 56) u120 120),Z389,Z389⟩,Z1413,(R u113 Z2553 113),(R (R Z4793 u20 20) u84 84)⟩,⟨⟨Z548,(R (R Z7017 u44 44) u108 108),Z548,Z548⟩,(R u93 Z1593 93),(R u113 Z2939 113),Z5001⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5273 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,Z7575,Z1099,Z1099⟩,(R u103 Z2015 103),Z3460⟩,⟨⟨Z290,(R (R Z5490 u56 56) u120 120),Z290,Z290⟩,(R u93 Z1292 93),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3856⟩,⟨⟨(R u65 Z447 65),(R (R Z5859 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1460 u84 84),(R u113 Z2605 113),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z568,(R (R Z7188 u16 16) u80 80),Z568,Z568⟩,Z1752,Z3018,(R (R Z5074 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5329 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z7690 u44 44) u108 108),Z1141,Z1141⟩,(R u103 Z2061 103),Z3546⟩,⟨⟨Z331,Z5541,Z331,Z331⟩,Z1336,(R u109 Z2420 109),Z3884⟩,⟨⟨Z496,(R (R Z6785 u16 16) u80 80),Z496,Z496⟩,(R u62 (R u29 Z1504 29) 62),(R u49 Z2682 49),Z4910⟩,⟨⟨(R (R Z696 u13 13) u46 46),(R (R Z7301 u16 16) u80 80),(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,(R u103 Z1809 103),Z3051,Z5104⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),Z178,Z178⟩,Z1181,(R (R Z2158 u44 44) u46 46),Z3619⟩,⟨⟨Z356,(R (R Z5613 u56 56) u120 120),Z356,Z356⟩,Z1370,(R u113 Z2506 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z518,(R (R Z6925 u44 44) u108 108),Z518,Z518⟩,(R u29 Z1555 29),(R (R Z2785 u102 102) u126 126),Z4954⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7424 u16 16) u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1851,(R (R Z3234 u61 61) u64 64),(R (R Z5174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u38 Z1940 38),Z3390⟩,⟨⟨Z261,Z5447,Z261,Z261⟩,(R Z1248 u84 84),(R Z2240 u108 108),Z3773⟩,⟨⟨Z398,Z5732,Z398,Z398⟩,Z1425,(R u113 Z2557 113),Z4799⟩,⟨⟨Z555,(R (R Z7074 u16 16) u80 80),Z555,Z555⟩,Z1606,(R u62 Z2953 62),(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5298,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z7605 u44 44) u108 108),Z1114,Z1114⟩,(R u103 Z2022 103),Z3465⟩,⟨⟨(R Z298 u102 102),(R (R Z5505 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1307,(R (R Z2381 u102 102) u126 126),Z3868⟩,⟨⟨Z471,Z6723,Z471,Z471⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2615 113),Z4842⟩,⟨⟨Z599,(R (R Z7194 u16 16) u80 80),Z599,Z599⟩,(R (R Z1760 u97 97) u102 102),(R u124 Z3026 124),(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5341 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,(R (R Z7741 u44 44) u108 108),Z1145,Z1145⟩,(R (R Z2082 u102 102) u120 120),Z3566⟩,⟨⟨(R u103 Z335 103),(R (R Z5568 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1348,(R u109 Z2424 109),(R (R Z4735 u20 20) u84 84)⟩,⟨⟨Z500,Z6821,Z500,Z500⟩,(R u29 Z1508 29),(R u113 Z2714 113),Z4920⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z7363 u44 44) u108 108),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1821,(R u128 (R u124 Z3085 124) 128),Z5116⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1195,(R Z2183 u108 108),Z3672⟩,⟨⟨Z363,(R (R Z5649 u56 56) u120 120),Z363,Z363⟩,Z1383,(R u113 Z2512 113),Z4770⟩,⟨⟨Z525,Z6950,Z525,Z525⟩,(R u29 Z1565 29),(R u103 Z2827 103),Z4965⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z7428 u16 16) u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1863,(R u128 (R u124 Z3296 124) 128),(R (R Z5189 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5243 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u38 Z1950 38) u46 46),Z3417⟩,⟨⟨(R u38 Z265 38),Z5457,(R u38 Z265 38),(R u38 Z265 38)⟩,(R (R Z1252 u84 84) u120 120),(R u45 Z2306 45),Z3800⟩,⟨⟨(R Z403 u80 80),Z5742,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u124 Z1443 124),(R u49 Z2577 49),Z4806⟩,⟨⟨Z559,Z7110,Z559,Z559⟩,(R (R Z1630 u16 16) u64 64),(R u124 Z2975 124),(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5313 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1122,Z7649,Z1122,Z1122⟩,(R u103 Z2027 103),Z3498⟩,⟨⟨Z305,Z5522,Z305,Z305⟩,Z1317,(R u45 Z2386 45),Z3876⟩,⟨⟨Z478,(R (R Z6749 u16 16) u80 80),Z478,Z478⟩,(R u93 Z1489 93),Z2628,(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7208 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1765,(R u124 Z3031 124),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z5351 u20 20) u84 84),Z139,Z139⟩,⟨Z1151,(R (R Z7751 u44 44) u108 108),Z1151,Z1151⟩,(R u109 Z2116 109),Z3591⟩,⟨⟨(R u103 Z342 103),(R (R Z5583 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1356,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z4740⟩,⟨⟨Z504,(R (R Z6856 u44 44) u108 108),Z504,Z504⟩,(R u93 Z1528 93),Z2734,Z4932⟩,⟨⟨Z724,(R (R Z7402 u16 16) u80 80),Z724,Z724⟩,Z1828,(R u124 Z3093 124),Z5132⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5407 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1199,(R Z2188 u108 108),Z3719⟩,⟨⟨Z372,Z5662,Z372,Z372⟩,Z1402,(R u49 Z2525 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z539,Z6984,Z539,Z539⟩,(R u29 Z1569 29),Z2831,Z4969⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7435 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1869 u108 108),Z3321,(R (R Z5196 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5257,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z7524 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2008 103),Z3454⟩,⟨⟨Z281,Z5466,Z281,Z281⟩,(R Z1278 u17 17),(R u109 Z2315 109),Z3830⟩,⟨⟨(R u1 Z420 1),(R (R Z5839 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1451,(R u49 Z2590 49),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨Z563,(R (R Z7138 u44 44) u108 108),Z563,Z563⟩,(R u128 Z1650 128),(R u124 Z2987 124),Z5066⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5320 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1134,Z7662,Z1134,Z1134⟩,(R u38 Z2041 38),Z3524⟩,⟨⟨(R Z323 u39 39),Z5531,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1327,(R u109 Z2409 109),Z3880⟩,⟨⟨Z489,(R (R Z6780 u16 16) u80 80),Z489,Z489⟩,Z1500,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨Z671,(R (R Z7293 u16 16) u80 80),Z671,Z671⟩,(R u103 Z1797 103),(R u124 Z3035 124),Z5091⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5362 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1169,(R (R Z7777 u44 44) u108 108),Z1169,Z1169⟩,(R Z2133 u97 97),Z3614⟩,⟨⟨(R u103 Z346 103),Z5601,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1360,(R (R Z2483 u80 80) u108 108),Z4753⟩,⟨⟨Z509,Z6889,Z509,Z509⟩,(R u93 Z1534 93),(R u62 (R u38 Z2754 38) 62),(R (R Z4941 u20 20) u84 84)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7415 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1837,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5424,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1204,(R Z2212 u44 44),Z3756⟩,⟨⟨Z380,(R (R Z5689 u56 56) u120 120),Z380,Z380⟩,Z1409,(R u113 Z2549 113),(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z544,Z7004,Z544,Z544⟩,(R u93 Z1583 93),(R u49 Z2895 49),Z4980⟩,⟨⟨Z936,(R (R Z7445 u16 16) u80 80),Z936,Z936⟩,(R u45 (R u38 Z1880 38) 45),Z3333,(R (R Z5202 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19954 ok19954)
