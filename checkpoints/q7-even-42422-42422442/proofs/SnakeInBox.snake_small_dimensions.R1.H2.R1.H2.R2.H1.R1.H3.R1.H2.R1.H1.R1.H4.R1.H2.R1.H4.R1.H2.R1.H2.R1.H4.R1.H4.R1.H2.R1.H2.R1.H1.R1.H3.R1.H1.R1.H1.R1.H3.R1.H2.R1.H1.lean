import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 936845488106897456) (lf 57349)) (node (lf 1035927981531652230) (lf 131952938975276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819226783) (lf 828747553117241358) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 7305649321597894688782) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110511187370117) (lf 3359063) (lf 8560262136579375169606) (lf 110511187370117)) (node (lf 61026049777679) (lf 8855247890182446678046) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 828753601303609382) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 127553416003606) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035389090457605750796) (lf 100065222246416) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 7969660047360073564168) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084186217) (lf 108863999754296) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7896026205551422750854) (lf 6715326495137909162008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 131954281152576) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 8707754990291166740488) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896665) (lf 7305793448880598712356) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 8560172056890246201400) (lf 2483134469)) (node (lf 7046733833) (lf 117659824472116) (lf 7046733833) (lf 7046733833)) (node (lf 106115624304816) (lf 891797948303196180) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990891) (lf 130851816718356) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 8781695128555888640080) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 7896125284738862252062) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 1098975076504469552) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177963) (lf 8560081966206000955414) (lf 16175177963) (lf 16175177963))) (node (node (lf 936845489248256136) (lf 7084324422609508073488) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 7084369478396991160372) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 108860778528776) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 13154385988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462613) (lf 7527082313574408159256) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 8855446073854818779212) (lf 12953526453) (lf 12953526453)) (node (lf 14564270233) (lf 9003056017858387312648) (lf 14564270233) (lf 14564270233)) (node (lf 16443613405) (lf 9076843009546522525732) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1044936277210497080) (lf 1105927)) (node (lf 26941055082509) (lf 1638472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468229559387750471) (lf 1098963531296833558) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15906676933) (lf 7674638249566820237332) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 3457393) (lf 1071986462277091436) (lf 918828891447050372)) (node (lf 4362477615) (lf 7896017206044386557996) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 107762542444612) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 101166076067876) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 98966248267922) (lf 7379517363785671557136) (lf 98966248267922) (lf 98966248267922)) (node (lf 9002857885867424759972) (lf 9371864822732938641460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711205956) (lf 6789149491433807593480) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577880243) (lf 127557845188696) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 8265042148516679974936) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 828747552714588168) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 96766418878476) (lf 1728715) (lf 1728715)) (node (lf 140204243140798) (lf 882796795020214310) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8781623064364780814404) (lf 13355835527)) (node (lf 103915728511117) (lf 139654083887216) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 16510050422) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 7969885233938512265236) (lf 15638257831) (lf 15638257831))) (node (node (lf 711647915559436422) (lf 3539327) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783085) (lf 7896125292435443646508) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 1108016360619688046) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374758) (lf 118758396592166) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87421443301511) (lf 139647641436176) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 7896125297933001785398) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 7231952413996934955016) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 135256305746036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99517413499013) (lf 98966650126366) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 747682759690207244) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 828739305840508940) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 7969876242132420296752) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 9076770958549554233392) (lf 1106053)) (node (lf 7046750245) (lf 105564793733166) (lf 7046750245) (lf 7046750245)) (node (lf 1581121) (lf 1044920335231418382) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 82473304375316) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 900799099506311300) (lf 3277145) (lf 972886379753832518) (lf 900799099506311300)) (node (lf 91277957943850287122169870) (lf 7527091324072197799966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906183) (lf 972868789379727398) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 10067378198) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 1179664) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 8855301942174068244526) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078722576) (lf 6051207670890045292552) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084186161) (lf 129754720993336) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 48929945346069) (lf 8855148807692109463576) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8855446067257749012544) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7969930263337716285448) (lf 5973286937) (lf 5973286937)) (node (lf 16577667257) (lf 8781532974780047196196) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 7674737348549831868472) (lf 4630814725)) (node (lf 7046897673) (lf 105565330604086) (lf 7046897673) (lf 7046897673)) (node (lf 5167980613) (lf 81372450611220) (lf 5167980613) (lf 5167980613)) (node (lf 7047258181) (lf 6125057704176870785044) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270329483268) (lf 3178857) (lf 1062963869859545168) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 8855401012569777553438) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262138234951729288) (lf 891813891691561016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 7674674279463350894614) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 9371720687753653223440) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 9371765743541136310324) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898621072) (lf 130851011411976) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132506789224625) (lf 129755660517446) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007063) (lf 7084369463003828371480) (lf 119309428007063) (lf 119309428007063)) (node (lf 516157) (lf 131956428636256) (lf 516157) (lf 516157)) (node (lf 761931) (lf 6051171644292049518604) (lf 761931) (lf 761931)) (node (lf 16376496316) (lf 7305703377987562766374) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 8560181070686570725444) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 1671244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1468229559387742214) (lf 11140382747) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15369543845) (lf 792714906867990548) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204103) (lf 3309943) (lf 17043571204103) (lf 17043571204103)) (node (lf 62126769446959) (lf 7527091331768779194412) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827885064449117683724) (lf 1071965573368102982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574767) (lf 118758262374436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 8560036922513145774088) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 135254426697816) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777399830) (lf 7896125281440327368728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 972862740790706184) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 127552744914956) (lf 1810525) (lf 1810525)) (node (lf 70927023743041) (lf 972868787567788070) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 8707908145663846449220) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 7379472335485979164702) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 828752501791981604) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8560226080294565445652) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 6641512492847125954576) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 117659287601196) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707800064226900869260) (lf 5534653800828964536328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 11141120038) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879239) (lf 95667712540696) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 139650191573046) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 8560117987306438590472) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880247) (lf 6789149506826970382372) (lf 16577880247) (lf 16577880247))) (node (node (lf 125355869642884) (lf 112160789856286) (lf 125355869642884) (lf 125355869642884)) (node (lf 4228309023) (lf 891797947766325260) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1044912087954685964) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 882802292578353200) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 9076843016143592292400) (lf 1204359)) (node (lf 3825524745) (lf 117659421818926) (lf 3825524745) (lf 3825524745)) (node (lf 11806492703664705601592) (lf 85221681659918) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876645) (lf 96766955749396) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3539291) (lf 9076843028238220197958) (lf 1138699)) (node (lf 131403519221931) (lf 105563719991326) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035269) (lf 91269868027942) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 8560027923010472411158) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 6420178585559972954128) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308953267) (lf 9371846805035894243374) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 7674521149379438624776) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129454063665) (lf 108864805060676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 9371864833728054919240) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 936823497874341896) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 9076689887159191650340) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 8560226100085774745656) (lf 13221568645)) (node (lf 7181017131) (lf 139650191573046) (lf 7181017131) (lf 7181017131)) (node (lf 11953940561512800755716) (lf 747682760361295894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852564517) (lf 8707601874500905631764) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3195245) (lf 9076843038133824847960) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 1071957876786708536) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 8560172038198548529174) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 8855220860888101011472) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8855301945472603127860) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 6125057697579801018376) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 13288603718) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828746454143238280) (lf 7896026202248525037592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 698134917183275016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 6493920523659648335884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 9076590809066900946982) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 9076689904751377694788) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 139651667968076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575462789254) (lf 13154607172) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274535) (lf 7969822183543728963604) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703085) (lf 8265006130714777223212) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323595) (lf 1044949473161969744) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584176538450182190) (lf 134151425392676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47832447000599) (lf 8265042144118633463824) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 7527136373262611120182) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 7231916385199915925512) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 135255500439656) (lf 16443547829) (lf 16443547829))) (node (node (lf 999886538786652302) (lf 123155503644696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 1107970729612066824) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 6789140486433576091660) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 7305739412282139934768) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899086345) (lf 3195211) (lf 8781713136357328388164) (lf 4899086345)) (node (lf 8707655931444491223180) (lf 8855211861385427648542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 1044925283906158628) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1044916486001197076) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 83572547584016) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030833297) (lf 8855446056262632734764) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 78074452492296) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 114361021104176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 109961363914776) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7527172407557188288576) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 8560172030501967134728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 6789194542823244169252) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691372583) (lf 139648580960286) (lf 3691372583) (lf 3691372583)) (node (lf 8523341855) (lf 1071941932861472780) (lf 8523341855) (lf 8523341855)) (node (lf 70925010280529) (lf 91268994875406) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293453) (lf 8707755012281399296048) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1409359877) (lf 3522847) (lf 1071953476928258096) (lf 1409359877)) (node (lf 3288637449) (lf 105565196386356) (lf 3288637449) (lf 3288637449)) (node (lf 106115691389105) (lf 747682760227078164) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 114359142055956) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3440993) (lf 1071965571556163654) (lf 13624254603)) (node (lf 105015240155279) (lf 109961766567966) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 936845489918836784) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 8560036930209727168534) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 792713258540826760) (lf 8855148803294062952464) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 131953073193006) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 91268592222216) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 129755526299716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988180) (lf 95667712540696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719513) (lf 8265105225299742343240) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384921) (lf 9076770936559321677832) (lf 14564384921) (lf 14564384921)) (node (lf 1108019664322756792) (lf 8781623046772594769956) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 8781623057767711047736) (lf 11074183301)) (node (lf 11745452171) (lf 117660629778496) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878649892996) (lf 891797948437413910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443580645) (lf 7305658332095684329492) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 3244399) (lf 1071975467160813656) (lf 774698310208405636)) (node (lf 3288719405) (lf 7084360466799689891884) (lf 3288719405) (lf 3288719405)) (node (lf 44535388921925) (lf 972885282054144068) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 9076843001849941131286) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190675) (lf 98965710602256) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 8265042163909842763828) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852466245) (lf 8560027915313891016712) (lf 7852466245) (lf 7852466245)) (node (lf 16577896691) (lf 130855843250256) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667656) (lf 7896071238244798824472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548443) (lf 10402988040) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 666609719254876172) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186097745982) (lf 8560118003799113007142) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 9076734940747651481668) (lf 11208302727)) (node (lf 130303739125925) (lf 2080894) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964805) (lf 15570526312) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 7969876226739257507860) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477585) (lf 7896107278036934131756) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323589) (lf 1108004265991782488) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058031) (lf 101166210285606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546404981246148614) (lf 9371864802941729341456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 8560081958509419560968) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975260727) (lf 15838740588) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 1548469) (lf 698140415009931276) (lf 1548469) (lf 1548469)) (node (lf 8523620447) (lf 7674638245168773726220) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 8781478938181588418608) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110510650499207) (lf 3178833) (lf 8560226107782356140102) (lf 110510650499207)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1098968479434702884) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404873) (lf 107762206408726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175837705) (lf 86871082516496) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080961229026328720) (lf 7084369475098456277038) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 6789068426640514777096) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 130853695766576) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7895918115861830975622) (lf 131951596797976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 882780302345797640) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 7969822192339821985828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100067236438150) (lf 105564659515436) (lf 100067236438150) (lf 100067236438150)) (node (lf 17114341567) (lf 10403037198) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695248) (lf 130851414065166) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326223) (lf 7969930285327948841008) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 8560262124484747264048) (lf 90119)) (node (lf 3288653861) (lf 139649520484396) (lf 3288653861) (lf 3288653861)) (node (lf 17114325167) (lf 891797947900542990) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 8560027918612425900046) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187435657) (lf 3424599) (lf 8707836089169320017990) (lf 110511187435657)) (node (lf 91276186993368266130636814) (lf 9371756724247253647390) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013063) (lf 882796796832153638) (lf 119311039013063) (lf 119311039013063)) (node (lf 1080992019110461640) (lf 130851950936086) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389090457605750792) (lf 105562780467216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3691421747) (lf 8855256906177794457646) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 8559955857719852957704) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 114361557975096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 139650862661696) (lf 3825655861) (lf 3825655861)) (node (lf 48934106505241) (lf 8781541966586139164680) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896633) (lf 7969876235535350530084) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 8781532985775163473976) (lf 4630618117)) (node (lf 3825606665) (lf 123157382692916) (lf 3825606665) (lf 3825606665)) (node (lf 106115624272048) (lf 972862741596012564) (lf 106115624272048) (lf 106115624272048)) (node (lf 133056612319460) (lf 134150351650836) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42334217707533) (lf 3195235) (lf 9076843033735778336848) (lf 42334217707533)) (node (lf 105015105872015) (lf 117658348077086) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769540) (lf 1107982275759226928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873101) (lf 9076590800270807924758) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 936845489248239752) (lf 7379472327789397770256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 100067638165556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1008921229187940496) (lf 114358336749576) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057856721) (lf 114362497499206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 9076842994153359736840) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443613373) (lf 1044925282094219300) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1098979472739041336) (lf 1006706695)) (node (lf 59926672416805) (lf 117661166649416) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468220762355195910) (lf 1107970730551590934) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906676901) (lf 8560081965106489327636) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401540) (lf 3482023) (lf 1099008060041363564) (lf 918828891648401540)) (node (lf 3288719377) (lf 8264952087519248678956) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 936857584546742342) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 107763145932836) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 7527091316375616405520) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200349672228290580) (lf 7231871349203642138632) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1108019665060905138) (lf 129756868477016) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269899) (lf 8855337958876459368472) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 882790748243132424) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 108861046964236) (lf 1728667) (lf 1728667)) (node (lf 140203706269886) (lf 891803994274971686) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 9002983993249698086980) (lf 11208417415)) (node (lf 130304812916909) (lf 6420241643651337650206) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 1269888) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 8560181044298291658772) (lf 16577847527) (lf 16577847527))) (node (node (lf 783705509597364358) (lf 83572547584016) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526737) (lf 8265060173910305767468) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886822541) (lf 134150821511284) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 127554489745446) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985504407) (lf 9372026932528314974224) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 8855355989767643299894) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 7305739390291907379208) (lf 135804250415255) (lf 135804250415255)) (node (lf 113039213249465437307715638) (lf 16375611508) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 125906229502117) (lf 100066161770526) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 792718755963994124) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9002947933666353479692) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 8560172052492199690288) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 972874285125926960) (lf 1138821)) (node (lf 3825606695) (lf 109962840309806) (lf 3825606695) (lf 3825606695)) (node (lf 70922862534705) (lf 1071941932995690510) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709958062288) (lf 7674521155976508391444) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 900803497552822404) (lf 3293529) (lf 8707908146763358076998) (lf 900803497552822404)) (node (lf 91277957943850287122137102) (lf 100066161770526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502125705) (lf 1044926383417786406) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 6125057705276382412822) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 131951059927056) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 9371810776238875213870) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 6124994647185017716744) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722499121) (lf 130854232637496) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759301641) (lf 9371657641756916432920) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 112163608428616) (lf 3825655833) (lf 3825655833)) (node (lf 53332287234073) (lf 8560226073697495678984) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443580633) (lf 882795695508586532) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 7969885253729721565240) (lf 9463472261)) (node (lf 10920940896786848186376) (lf 112162400469046) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 6778626117) (lf 81372451397652) (lf 6778626117) (lf 6778626117)) (node (lf 7047258149) (lf 6789140490831622602772) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3211625) (lf 1071971069114302544) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 9371909846634584522782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 936849887965347896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307900154029) (lf 7969822184643240591382) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 7527136372163099492404) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609772716176) (lf 134149546344456) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 130855172161606) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094446217) (lf 7379517368183718068248) (lf 101715094446217) (lf 101715094446217)) (node (lf 499755) (lf 139654083887216) (lf 499755) (lf 499755)) (node (lf 778323) (lf 5534689831825006821388) (lf 778323) (lf 778323)) (node (lf 16376365244) (lf 7674638259462424887334) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 8707755023276515573828) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 117661435084876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126458200129735) (lf 11141341222) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3342711) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688721) (lf 100067101294636) (lf 62125695688721) (lf 62125695688721)) (node (lf 100344827939109294114947084) (lf 1107994370387132486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995246) (lf 127554355527716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17044108140563) (lf 8855301925681393827856) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499191) (lf 8855446060660679245876) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9076545756577952743432) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 14496563288) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777399822) (lf 8855355973274968883224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 1044920334828765192) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 130851279847436) (lf 794717) (lf 794717)) (node (lf 70927023611969) (lf 9076843010646034153510) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3260743) (lf 8781695121958818873412) (lf 1122313)) (node (lf 130303739076749) (lf 7527046288075924013086) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 882795697320525860) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 936830094944108564) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 7084234350616960499728) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 123156845821996) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854109071898132620) (lf 76974940848136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 101166881374256) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 8855401025763917086774) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 7305793433487435923464) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 7969741127546529169444) (lf 17114783975) (lf 17114783975))) (node (node (lf 125356406513796) (lf 1294366) (lf 125356406513796) (lf 125356406513796)) (node (lf 8523341879) (lf 936833944040112140) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 6051198666989325418510) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 7674737344151785357360) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1044931879163985968) (lf 1204363)) (node (lf 7046897703) (lf 131953073193006) (lf 7046897703) (lf 7046897703)) (node (lf 11806492703664705601584) (lf 698140415546802196) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 876647) (lf 101165002326036) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3318163) (lf 1044943973791891526) (lf 1006739467)) (node (lf 105015240155303) (lf 7896071241543333707806) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 828759098861748272) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 9076536757075279380502) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 6715326490739862650896) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 112161863598126) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 7969669054559328321544) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926083956785) (lf 114362363281476) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 48929945329673) (lf 7084333434206809341976) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543129) (lf 117661166649416) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 8560262102494514708488) (lf 123709622509721) (lf 123709622509721)) (node (lf 135256306680024) (lf 891802894763343908) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 8781587028970692018232) (lf 10000375941)) (node (lf 11745468587) (lf 109964048269376) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 792718756635082774) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 9002749779680795328532) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3244397) (lf 1044953869396541528) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 7895990184446622285868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 1107986673805738040) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 7674737329858134196246) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 9371729694952907980816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7527172400960118521908) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 6493992579054663139336) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367650955440) (lf 118761215164496) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972861642219094152) (lf 9371765728147973521432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 698136016694919176) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 6789068428839538032652) (lf 1827037) (lf 1827037)) (node (lf 70927023792239) (lf 7231952430489609371686) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 891820486949388356) (lf 4765048839)) (node (lf 97318390292645) (lf 1753174) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200121478) (lf 13288824902) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986864231) (lf 8560117993903508357140) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 8855301941074556616748) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 1071971070926241872) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 135250937036836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650327059) (lf 8855337954478412857360) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 7305703361494888349704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 15570305128) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459926) (lf 131951596797976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 85221279006728) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 8560027917512914272268) (lf 1810637) (lf 1810637)) (node (lf 3219847) (lf 7674674293757002055728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899151881) (lf 3391821) (lf 1062957272789778500) (lf 4899151881)) (node (lf 8707709976289488486540) (lf 9371720695450234617886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 1071946878649925659) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 90170020102166) (lf 7584161865) (lf 7584161865))) (node (node (lf 26939175854089) (lf 7895891089861657165840) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607889) (lf 9372026947921477763116) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 81372987424776) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 118759067680816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532423) (lf 112160387203096) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 8781532959386884407304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 7969786163542802956324) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144912193109417990) (lf 95669054717996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575607) (lf 1107970729880502284) (lf 12953575607) (lf 12953575607)) (node (lf 106390194929471084095537232) (lf 96766553096206) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162383) (lf 8781541988576371720240) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 2483101701) (lf 3309861) (lf 7305793459875714990136) (lf 2483101701)) (node (lf 7046832165) (lf 109963242962996) (lf 7046832165) (lf 7046832165)) (node (lf 869299194305118384) (lf 792718756500865044) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 118757188632596) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3473761) (lf 8560262142076933308496) (lf 11476787339)) (node (lf 131404458762415) (lf 7896107270340352737310) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668971721) (lf 972874286937866288) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 7305703369191469744150) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936828446616682632) (lf 9371657637358869921808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 96766150443016) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107185) (lf 130855037943876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560988168) (lf 8855220865286147522584) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526455) (lf 117661435084876) (lf 12953526455) (lf 12953526455)) (node (lf 15101272265) (lf 972852294893371400) (lf 15101272265) (lf 15101272265)) (node (lf 135255501242552) (lf 9076770951952484466724) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 9076770962947600744504) (lf 13221666949)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 125357748953220) (lf 972862741730230294) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638241477) (lf 747678910594203668) (lf 15638241477) (lf 15638241477))) (node (node (lf 918813498284261508) (lf 3285391) (lf 8781713156148537688168) (lf 918813498284261508)) (node (lf 35737416622125) (lf 7379508371979579588652) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 1044942876092203076) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 1044917585512824854) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 8855247882485865283600) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 8855337974269622157364) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973254165) (lf 9076536749378697986056) (lf 5973254165) (lf 5973254165)) (node (lf 16443662547) (lf 134154378182736) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850651272) (lf 8855301930079440338968) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564851) (lf 738675560167014408) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 82472767504396) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 828753599491670054) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 936856483223175236) (lf 13355786375)) (node (lf 103915728511141) (lf 131955757547606) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 15838961772) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 8560172037099036901396) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3441023) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834161) (lf 8265042159511796252716) (lf 7583834161) (lf 7583834161)) (node (lf 114912724033677) (lf 1071984265065775208) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 107763280150566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421443301523) (lf 117657408552976) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 7896107283534492270646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 8781442887394336833544) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975162455) (lf 134156391448686) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3557138469) (lf 9372026936926361485336) (lf 3557138469) (lf 3557138469)) (node (lf 1548461) (lf 10403020812) (lf 1548461) (lf 1548461)) (node (lf 6510338079) (lf 8560081960708442816524) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 9076626843361478115376) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 9002947965552190685254) (lf 110511187370119)) (node (lf 26941189316623) (lf 9371729702649489375262) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 1107975678689460260) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 108861718052886) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361882121) (lf 94567664025616) (lf 44531361882121) (lf 44531361882121)) (node (lf 8855301943827497320592) (lf 7379517380278345973806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395921) (lf 7231790284410349322248) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084202577) (lf 135251742343216) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7896026205551489900690) (lf 139648178307096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 8265060184905422045248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 7674737322161552801800) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 8560118002699601379364) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 126456052433063) (lf 112161729380396) (lf 126456052433063) (lf 126456052433063)) (node (lf 12819292335) (lf 738675560569667598) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450662480) (lf 135249460641806) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3408145) (lf 8560226095687728234544) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 8707836077074692112432) (lf 155659)) (node (lf 3825524773) (lf 98967723868206) (lf 3825524773) (lf 3825524773)) (node (lf 17114325151) (lf 936833944174329870) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 9002749776382260445198) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 684626317392527492) (lf 3490135) (lf 8781623065464292442182) (lf 684626317392527492)) (node (lf 91277957943850287122169894) (lf 7084369466302363254814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 891803996086911014) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 134150485868566) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 109960827043856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3557187603) (lf 9371765740242601426990) (lf 3557187603) (lf 3557187603)) (node (lf 12396644407632368042000) (lf 666607520231620616) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695729) (lf 118759604551736) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13745439023113) (lf 7526983234382605828120) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 8855401031261475225664) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 9076689871766028861448) (lf 6510288969) (lf 6510288969)) (node (lf 16577798361) (lf 8560172045895129923620) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 2483200005) (lf 3440941) (lf 9076680890955053170744) (lf 2483200005)) (node (lf 7046897713) (lf 131953475846196) (lf 7046897713) (lf 7046897713)) (node (lf 106115490054320) (lf 1044920335634071572) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315726437) (lf 135249863294996) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 1044949471350030416) (lf 9887797105876965343236)) (node (lf 131404458746023) (lf 131951999451166) (lf 131404458746023) (lf 131404458746023)) (node (lf 7969930299079227113608) (lf 96767426166832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873069) (lf 792716006379618326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 94567664025616) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 7896026217641687826484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823225868432) (lf 118756383326216) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057856689) (lf 118760544075846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 7896017195049270280216) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 131955757547606) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 1044909888931430408) (lf 778333) (lf 778333)) (node (lf 16443482301) (lf 9003074047650059616292) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 7674737355146901635140) (lf 1543577607)) (node (lf 59926672416781) (lf 131954818023496) (lf 59926672416781) (lf 59926672416781)) (node (lf 1468229558448218118) (lf 85222218530838) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443547845) (lf 8781442893991406600212) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3211639) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 8855247897879028072492) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162573) (lf 972886381565771846) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574827) (lf 108862657576996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 98966046916740) (lf 100065222246416) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262711205908) (lf 7674593206973476683784) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007157) (lf 130856380121176) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 9371846792941266337816) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 891797947497889800) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 114358605185036) (lf 1663131) (lf 1663131)) (node (lf 1148553160883421374) (lf 8560226090190170095654) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 9076770969544670511172) (lf 13355901063)) (node (lf 130304007577741) (lf 6641602572536254922782) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 747687708499165220) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 8707754996888236507156) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206245908618) (lf 5829855753602429288464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 132503030849709) (lf 8855355984270085161004) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 135250333139062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374702) (lf 130853024677926) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118208171548823) (lf 86871619387416) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 7674674271766769500168) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783987) (lf 16509829238) (lf 17114783987) (lf 17114783987))) (node (node (lf 98967590576260) (lf 105563719991326) (lf 98967590576260) (lf 98967590576260)) (node (lf 8523358271) (lf 828747552983023628) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 936825696897597452) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 8707908134668730171440) (lf 1204357)) (node (lf 3288653833) (lf 112161863598126) (lf 3288653833) (lf 3288653833)) (node (lf 11806208975238779568176) (lf 1098963530759962638) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709823844560) (lf 8559964871516177481748) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 900803498022609030) (lf 3359067) (lf 8781695123058330501190) (lf 900803498022609030)) (node (lf 97318524510375) (lf 8855256897381701435422) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 1071947981182058534) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 7305649325995941199894) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 139647641436176) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 7527172397661583638574) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 7231799291609604079624) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084153425) (lf 135252279214136) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 48929945346057) (lf 6420241640352802766872) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543157) (lf 7896125307828606435400) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210438467608) (lf 9002947931467330224136) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443580601) (lf 7969885242734605287460) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 8560181064089500958776) (lf 10000343173)) (node (lf 3154485291) (lf 1490998) (lf 3154485291) (lf 3154485291)) (node (lf 5167947781) (lf 10403102742) (lf 5167947781) (lf 5167947781)) (node (lf 7315693637) (lf 7305649324896429572116) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3228009) (lf 8707908156658962727000) (lf 112709673787531)) (node (lf 8781505959783715651750) (lf 9372026940224896368670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 972878684984377400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177957) (lf 7305793441184017317910) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 105565196386356) (lf 134702322573461) (lf 134702322573461)) (node (lf 712787) (lf 135249057988616) (lf 712787) (lf 712787)) (node (lf 1085498367919587504) (lf 134153707094086) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 119307280490633) (lf 7527091320773662916632) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 8855446079352376918102) (lf 516139) (lf 516139)) (node (lf 778315) (lf 81373255860236) (lf 778315) (lf 778315)) (node (lf 15839494332) (lf 7969786164642314584102) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 123158993305676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117661167575174) (lf 11812429872) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449944167) (lf 7305739396888977145876) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362477613) (lf 7527136367765052981292) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114897932) (lf 108862054072390) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584177088541573166) (lf 129753378816036) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 30238650343447) (lf 7527172381168909221904) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 9372026952319524274228) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 747672313524437000) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007269) (lf 129757942218856) (lf 2007269) (lf 2007269))) (node (node (lf 105014031999119) (lf 9371864807339775852568) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 1071941932593037320) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 135249326424076) (lf 6510321741) (lf 6510321741)) (node (lf 70926084087873) (lf 1044926381605847078) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1677860873) (lf 3293511) (lf 9076843027138708570180) (lf 1677860873)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 891802896575283236) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 8560262109091584475156) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 7379382255796850196496) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 131952938975276) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 6789032397843495747592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 107763951239216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 9371909859828724056118) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 7674728314962298044424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 8560036937906308562980) (lf 17114783959) (lf 17114783959))) (node (node (lf 1026919682631049348) (lf 117658348077086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228243487) (lf 972862741059141644) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 6051207674188580175886) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 7969885249331675054128) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 80273610948740) (lf 3473695) (lf 8781713125362212110384) (lf 80273610948740)) (node (lf 7046750217) (lf 139649654702126) (lf 7046750217) (lf 7046750217)) (node (lf 11806492703664705568816) (lf 10403086356) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1594336947366314084) (lf 107762072190996) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 2885804043) (lf 3375457) (lf 8781713137456840015942) (lf 2885804043)) (node (lf 97318524477583) (lf 8855301933377975222302) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 882802294390292528) (lf 128107668906181) (lf 128107668906181)) (node (lf 1071986469458493610) (lf 6789149499130388987926) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 114910844559501) (lf 7084261372214724771856) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089971177462849682) (lf 8855355985369596788782) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556881) (lf 8559964864919107715080) (lf 123709085556881) (lf 123709085556881)) (node (lf 111225898279995991998988336) (lf 118760409858116) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 48932092846101) (lf 7379481339386699038744) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384969) (lf 8707836055084459556872) (lf 14564384969) (lf 14564384969)) (node (lf 135256306679992) (lf 8560262117887677497380) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 936849886153408568) (lf 11074117765)) (node (lf 11611234443) (lf 112163071557696) (lf 11611234443) (lf 11611234443)) (node (lf 125358017413317) (lf 828747553654112278) (lf 125358017413317) (lf 125358017413317)) (node (lf 107598678076773038304034852) (lf 9076536755975767752724) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112711552868493) (lf 3309933) (lf 8781713147352444665944) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 8855220876281263800364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128656552321162) (lf 101165472677944) (lf 128656552321162) (lf 128656552321162)) (node (lf 16175177901) (lf 8560181045397803286550) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 7084360451406527102992) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 133055269986450) (lf 6789140484234552836104) (lf 133055269986450) (lf 133055269986450)) (node (lf 1085497268139327664) (lf 127557308317776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 972878684850667668) (lf 7527136356769936703512) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 698139315229851656) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 7674512144379207122956) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186634747998) (lf 7674674288259443916838) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 7969930296323065118788) (lf 9597689991)) (node (lf 130304007577771) (lf 1835104) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 13959913552) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 7305793440084505690132) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446957) (lf 9371810775139363586092) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 1044953871208480856) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 11006902308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836371475) (lf 112159850332176) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 7896071254737473241142) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 7674638242969750470664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 130857722298476) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 139648178307096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581245) (lf 698136016963354636) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 747674512547692556) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 7969822198936891752496) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 1071964472044535876) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1071946881670430756) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 96767089967126) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361898505) (lf 8855121781696298680336) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 7379508373079091216430) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62127843418185) (lf 6051198663690790535176) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202601) (lf 127555160834096) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118209782210711) (lf 1245208) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 8855337980866691924032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9002893888271801679880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8560081973902582349860) (lf 16577650871) (lf 16577650871))) (node (node (lf 100617059360903) (lf 98967589650476) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 85221547442188) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 114358739402766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 9076689893756261417008) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 4630585349) (lf 3211559) (lf 7674728341350577111096) (lf 4630585349)) (node (lf 3825508361) (lf 112162266251316) (lf 3825508361) (lf 3825508361)) (node (lf 869299194305118384) (lf 828747553519894548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3490145) (lf 972891877311971408) (lf 13624270987)) (node (lf 131403519221903) (lf 9371846796239801221150) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 1044931880975925296) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148749316948012) (lf 7674638250666331865110) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7674638247921714299016) (lf 6420241635954756255760) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864357) (lf 8855401021365870575662) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178546321) (lf 101164197019656) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 134153572876356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560971784) (lf 6715425574329711493144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416639129) (lf 131955086458956) (lf 12416639129) (lf 12416639129)) (node (lf 123709622395033) (lf 8707908112678497615880) (lf 123709622395033) (lf 123709622395033)) (node (lf 134155989614776) (lf 972867688056160292) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 972878683172438072) (lf 13221798021)) (node (lf 1053937981860438154) (lf 139650862661696) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 125358017388676) (lf 1044920335768289302) (lf 125358017388676) (lf 125358017388676)) (node (lf 15638241445) (lf 7231916391796985692180) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 1062977063999078504) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 7527082324569524437036) (lf 26941189365777) (lf 26941189365777)) (node (lf 42336231399437) (lf 1071964473856475204) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 91270471270436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810731505810817156) (lf 9371756716550672252944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852466197) (lf 738665114269679624) (lf 7852466197) (lf 7852466197)) (node (lf 16443662515) (lf 135253889826896) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 9371810764144247308312) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 747682759421771784) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (node (lf 140204243271902) (lf 7969876236634862157862) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8560262135479863541828) (lf 10134610055)) (node (lf 97318390243469) (lf 139652339056726) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 15973179502) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 9076680871163843870740) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703057) (lf 9371846803936382615596) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323533) (lf 1108013062084804712) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 108862791794726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 123154966773776) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 9371846809433940754486) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 9076590792574226530312) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 135255903092846) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528357404677) (lf 94568603549726) (lf 55528357404677) (lf 55528357404677)) (node (lf 1564735) (lf 738667307118845964) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7674674273965792755724) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7305793455477668479024) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 3244369) (lf 9076734941847163109446) (lf 84122371432581)) (node (lf 61026184060967) (lf 6715425577628246376478) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 90170356400164) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145189) (lf 114359276273686) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398541) (lf 95667175669776) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080969475564880016) (lf 7527091332868290822190) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192777) (lf 7305577260705321746440) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202545) (lf 11812208688) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7896026202252887867526) (lf 6346391613663047041048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 8855355995265201438784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 7969885227341442498568) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 9002839860469435924516) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 126455515504774) (lf 1409068) (lf 126455515504774) (lf 126455515504774)) (node (lf 12819292319) (lf 747682759824424974) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976316444752) (lf 9530507278) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3440913) (lf 8707800048277673082928) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3326231) (lf 8781623053369664536624) (lf 1161938600137375748)) (node (lf 2617548809) (lf 100067235512366) (lf 2617548809) (lf 2617548809)) (node (lf 9371810785588483047582) (lf 972862741193359374) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958095064) (lf 6789194530728616263694) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 9076770970644182138950) (lf 7379382255801213173892)) (node (lf 91277957880799342247591950) (lf 7379517371482252951582) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455614601) (lf 936839992360697894) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 135249997512726) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 112159850332176) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 105564793733166) (lf 7717953587) (lf 7717953587)) (node (lf 12396716465226405969936) (lf 82472499068936) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926084186193) (lf 127555697705016) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 31337759301653) (lf 86871619387416) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543159) (lf 9371909865326282195008) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 891787501600555016) (lf 6510288921) (lf 6510288921)) (node (lf 16577798329) (lf 8707745998485074772004) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 882806690624864312) (lf 4630683653)) (node (lf 7046832137) (lf 139650057355316) (lf 7046832137) (lf 7046832137)) (node (lf 1613893) (lf 1071941933398343700) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 9933160468) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 8781713142954398154832) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 882806692436803640) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726093) (lf 7305739397988488773654) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 8855211853688846254096) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 8855256909476329340980) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069898653840) (lf 127552476479496) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057660081) (lf 127556637229126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307280507017) (lf 9371756720948718764056) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 139652339056726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 78074720927756) (lf 761939) (lf 761939)) (node (lf 16376496348) (lf 6789194543922755797030) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 7969885260326791331908) (lf 2617319431)) (node (lf 59926403915789) (lf 139651399532616) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504451858438) (lf 11007123492) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443547813) (lf 9076590799171296296980) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3252619) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416622097) (lf 9371756731943835041836) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 1044943975603830854) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574823) (lf 114360215797796) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 98966248267908) (lf 8855256889685120040976) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 7969741112153366380552) (lf 1761367) (lf 1761367)) (node (lf 2007283) (lf 134154915053656) (lf 2007283) (lf 2007283))) (node (node (lf 10551960965571011592206) (lf 112160387203096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 936833943771676680) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 999920077649821850) (lf 118756651761676) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 70927023743073) (lf 8560262118987189125158) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 972885280242204740) (lf 13356032135)) (node (lf 103915460010125) (lf 7084324430306089467934) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 792723704772952100) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 8781541973183208931348) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206245908614) (lf 6420151563962208682000) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783057) (lf 9371864818334892130348) (lf 106114751783057) (lf 106114751783057)) (node (lf 8117504253868195217548) (lf 5460866824533992112136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788341934) (lf 135251071254566) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615582834823) (lf 94568200896536) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 7969822176946659196936) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 6494001601647080685604) (lf 16577880279) (lf 16577880279))) (node (node (lf 125356406571173) (lf 109961766567966) (lf 125356406571173) (lf 125356406571173)) (node (lf 4228309039) (lf 882790748511567884) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 972854493916626956) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 8781532981377116962864) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8781695110963702595632) (lf 1138823)) (node (lf 7046832167) (lf 1425454) (lf 7046832167) (lf 7046832167)) (node (lf 96718788228421268288241712) (lf 1107970730014720014) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 3391835) (lf 9003056051943247773766) (lf 900803498022609028)) (node (lf 97318524510351) (lf 9371765731446508404766) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013061) (lf 1107976778201088038) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943819) (lf 7969732112650693017622) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 6346391609265000529936) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 7305586267904576503816) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084153393) (lf 12349079608) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 48932092846103) (lf 7527046284777389129752) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 8855355999663247949896) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509769) (lf 9076734907762302648328) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443449529) (lf 8560181053094384680996) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 7969930289725995352120) (lf 11074084997)) (node (lf 3020251147) (lf 117659958689846) (lf 3020251147) (lf 3020251147)) (node (lf 6778560517) (lf 738675561106538518) (lf 6778560517) (lf 6778560517)) (node (lf 7852564549) (lf 7969732111551181389844) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3309929) (lf 8781695132953935151192) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 7084333445201925619756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1486246156249423882) (lf 1044936279022436408) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507057823949) (lf 7674728322658879438870) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 8264925050528321617936) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 8265006135112823734324) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 9127854088) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 135253218738246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119309428007049) (lf 100065759117336) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 9371954913417183887446) (lf 417835) (lf 417835)) (node (lf 680011) (lf 6051198665889813790732) (lf 680011) (lf 680011)) (node (lf 134156258083004) (lf 8560081975002093977638) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 9002902928456405270596) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 131955086458956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126457260597382) (lf 12349300792) (lf 126457260597382) (lf 126457260597382)) (node (lf 7047274567) (lf 7674674278363839266836) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288702993) (lf 105564659515436) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082885) (lf 972891879123910736) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584177088541540398) (lf 130852890460196) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 47830836387863) (lf 109960827043856) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 7379562420672666271798) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 6789194527430081380360) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007221) (lf 130857453863016) (lf 2007221) (lf 2007221))) (node (node (lf 855771350710796430) (lf 117657945423896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 1098963530357309448) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 9396289548) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 7231952435987167510576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 1044942874280263748) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 7895981169550786134046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 972867689868099620) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 972858891963138068) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 7526956208386795044880) (lf 26939175854093) (lf 26939175854093)) (node (lf 132504104607917) (lf 139649520484396) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 7969624018563054534664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084202605) (lf 108863462883376) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118208171532435) (lf 105563317338136) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 9372026953419035902006) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 7969876220142187741192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 747687706687225892) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 1044920335097200652) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8560181059691454447664) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 1062946277673500720) (lf 872488965)) (node (lf 3825606693) (lf 100067638165556) (lf 3825606693) (lf 3825606693)) (node (lf 11806492703664571351088) (lf 738675560972320788) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892581) (lf 108861583835156) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3408225) (lf 1062958372301406278) (lf 9597722763)) (node (lf 131403519221927) (lf 7527172388865490616350) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 891809493645049904) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 90169080578056) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 127556503011396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846089) (lf 7527055291976643887128) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639157) (lf 139651399532616) (lf 12416639157) (lf 12416639157)) (node (lf 119311441666201) (lf 8781623031379431981064) (lf 119311441666201) (lf 119311441666201)) (node (lf 135256306548920) (lf 8707836070477622345764) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 8560262128882793775160) (lf 13221601413)) (node (lf 15772000427) (lf 1572928) (lf 15772000427) (lf 15772000427)) (node (lf 112163609419908) (lf 882790749182656534) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906709733) (lf 738671711339446292) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3162479) (lf 1062968267906056280) (lf 112711552835717)) (node (lf 1450033) (lf 6715425585324827770924) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 891820488761327684) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 8560226081394077073430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3556974613) (lf 7527082309176361648144) (lf 3556974613) (lf 3556974613)) (node (lf 103915996881045) (lf 7896107282434980642868) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852466259) (lf 7969732104954111623176) (lf 7852466259) (lf 7852466259)) (node (lf 7986913395) (lf 129756331606096) (lf 7986913395) (lf 7986913395))) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548459) (lf 698140414741495816) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7969660049559096819724) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634616894) (lf 7969822193439333613606) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 8560226106682844512324) (lf 10134560903)) (node (lf 95119232770189) (lf 1966192) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 14496784472) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 7674728321559367811092) (lf 7986798663) (lf 7986798663))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695672337) (lf 109962706092076) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 1071975468972752984) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 96768163708966) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447049751) (lf 8855355968876922372112) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 9371810780636921724982) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 7969786148149640167432) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 135255768875116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8191210140077751713934) (lf 9371909843336049639448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 6789194529629104635916) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 8560118009296671146032) (lf 3293443) (lf 3293443)))) (node (node (node (lf 84122371432583) (lf 3539277) (lf 7969930297422576746566) (lf 84122371432583)) (node (lf 8707709976289488437388) (lf 7379481342685233922078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 1071946879522947108) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145191) (lf 101165136543766) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398543) (lf 9371630615761105649680) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564880044) (lf 98967723868206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535388905489) (lf 6493920521460625080328) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 129754184122416) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 9371846814931498893376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9076680864566774104072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 7231952429390097743908) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875364007) (lf 100067101294636) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 698140415144149006) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695256) (lf 118756785979406) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3244303) (lf 891809491833110576) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1409392645) (lf 3326247) (lf 7969876246530466807864) (lf 1409392645)) (node (lf 7046897701) (lf 1474612) (lf 7046897701) (lf 7046897701)) (node (lf 106115624304824) (lf 882790749048438804) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 129752305074196) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3514795) (lf 8707908152260916215888) (lf 13624500363)) (node (lf 131403384971431) (lf 112160789856286) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 1071953478740197424) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148748914294828) (lf 7969786155846221561878) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 936845489248256140) (lf 6641602564839673528336) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864341) (lf 9372026949020989390894) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353681) (lf 107761266884616) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 135253084520516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 139651667968076) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 8781695088973470040072) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 8781695104366632828964) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 8781695115361749106744) (lf 7231862348606289805445)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 7305703368091958116372) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401546) (lf 3375473) (lf 1071984263253835880) (lf 918828891648401546)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551710733) (lf 1107993270875504708) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 96768029491236) (lf 15906480301) (lf 15906480301))) (node (node (lf 83572884127876) (lf 7084369458605781860368) (lf 83572884127876) (lf 83572884127876)) (node (lf 6936804533563976614036) (lf 8855355988668131672116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852302357) (lf 6494001586253917896712) (lf 7852302357) (lf 7852302357)) (node (lf 16577880275) (lf 13959692368) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 109961363914776) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 792718755695558664) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 91268860657676) (lf 1826971) (lf 1826971)) (node (lf 140204243271870) (lf 8781532975879558823974) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 8707836088069808390212) (lf 11208351879)) (node (lf 130304007577765) (lf 139653010145376) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852103) (lf 16375832692) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 7674737328758622568468) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446929) (lf 112161729380396) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306960629957) (lf 1099009161364930670) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 114360350015526) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879251) (lf 131951059927056) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 792708309798223880) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086116386390102) (lf 15972958318) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10773348927599370608644) (lf 95668115193886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 8560117989505461846028) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 7674728336952530599984) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499205) (lf 3391829) (lf 936857582734803014) (lf 110510650499205)) (node (lf 61026184060943) (lf 98966650126366) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 792724804284579878) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 118757322850326) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 98965710602256) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564863632) (lf 100067235512366) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750363153) (lf 7674512142180183867400) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 107764488110136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551489900678) (lf 6641539518842936737816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 8560181037701221892104) (lf 5973401625) (lf 5973401625)) (node (lf 16577896681) (lf 828752499980042276) (lf 16577896681) (lf 16577896681))) (node (node (lf 126456052375686) (lf 117659287601196) (lf 126456052375686) (lf 126456052375686)) (node (lf 17114325175) (lf 792718756098211854) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 7231862345302922264590) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457297) (lf 8781587024572645507120) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p33327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b644b887f91a621fa915d1630b8e48a60988534a44f019c886428f8d1a0a3a912c64f0889080603183710401488e2a58446a4430d9446251e38cd6478a2b4c1ab240515962b48564800b0014067521f8cbe487602d844ea28b17648a2521b8e3e1a0a458c8d11161486631d91748fe7233c3f948b9918e22e290bc2450c5a131c8fa45638352158a8ecc63b23b148562f286089083235c42083b0a4270fe42105211a3f647ba906d20d00e9483e31b86890e2e1b02906c7e9109621bc221520b8c421b8a904c65f091a113a903c77506f148160cf808aa40700b404552018eea15ca8ffc28123fb11148fdc0cf0fee21a28fcc6190dc547de1db82aa900b233c40251f1806e47c22b1c56306d205ea8fac6870d3547ce14a9132a3e3138c21c44e189c213542e345658aca171a8f7c65508890a3e1478255013608f28f6c6e123d71d9431151e98092475a8b2c47f0d05232e42588ca9193098c8b248a391a2228c30a47638cae470c2a8886d0ec6224c46451e78eea114a8f2c6890d81478e1b381fea3c31a2437151df8e2e196c37151dd84760f1a8ecc03b23b1476e3309136a3b3125421d51d78cae152422351d5852e44ca8e9c1af0119474620285ed03a5473e42e8866a39b18248e5c5bd09c9472613284e30179471e31086e88aeb12048b945738ae616ec2ba511980ce44628e2c64522e9470e32b8551088d47060d391bf80ae022a8dec66906f7016c228437986f20eec1bd51bb8f821ba23fbc8c70fed46e6006800902ed46de0048178a36b128404651b380c2113a1a4c76d0ede05ea1a2c349076a0d12880c5e30c09231603391008abf157c225475f8c2a1d7c45188d1118946c62d991af87fe1f028d6c02b010a003c05e417f82fe384c0c98f0482ff06440cb8e1a82f705fc008817aa26b1dbc89a51aba35646b4765821d1e0d46b611082291d8146ae6938d1d043e345a8d4c03503c9469e1f185db22b146961c88383071a26a28d1d1a31c363c140c38e7ea347468c709818f1c11468e0ca81891ced468628c919f8b36182a8cec607093a1822413c8c3104d20ae42c882aa33708b414441ed8c9207b28ccc097017107561dc83b30bce07528cbc3fb06e546560948178a32704a40a14ffd9ffa3ffc3768ffaa1cb06fc87285c6840319ac100460d8b9e10f2305c60d0b66182a8c8c35911b7236c41ec8cd1079463e322843ca31b179c30240bb812e02ea8c5c09701c1462611a8014a30f0fd420d51858cb211128c1c053088d460618483c6a2ff00ec09f517d8cce188a2adc1310ab614d28bdc66722f301640fe486590ca233c3f151778022004c0705175892e45ce018843aa2e30f84207516f919e21928b6d16d22de3b8c1018ecaa2df086c1078ebca2db3afc77a82091dad45ae2dc85c509cd45a602b8086a2cf18a42368430a2cb09541e351638e76171a8b0c129027d030e2f684050f8502fe05f800b0185040627d8100a1b30ff486c5159a2b217da3bcc5e90ef21f028afc1bd07d205340e4515d8d02143c39a515b8bf245662099157913a227c42a41d3837e074a8aac3f90bca1f0433183d50ba2454e3d691518d12051a266c5e5229d132626485a90999453e1fc87c2a29b15543ed8812a297174c3d641478f561eb439c863f0c4505060a0800d028d109601784238c8e0ccc0f5408f884a0ecc211408d811e002404647d3807610da3e8c0070fa61f428a4c68f096915ae032856aa28f1d943e085bb0e8545162fc87b92287432444a50fb85c243ea8a0c899101b2334406456b8ad6443a89fc4030f8944f631d8434a27718f434151398cda07f289bc36503fd44d61ff87bea26719840fe513186220f1a897c03d0029137e32084df086944b623f9124a25708cc13648b7919e22da605cc0b0b8d44a6324803d087121864498860a24f1ca417e44838ac2120c22651258cbe113a891c0150143070c050512185260a341e348bb81462802444c8bb1111444604e80e08fc320642fc87e11141203e888880ea23f1b0c158511d8d121b8288dc2010cce19ac3e251198cda113a88bc66b03fd44560948176a2271434302511191ae2252887c66908a544363368452a21719b410051098b9e1434273510790be1fbe46387eea20b0f5421048b3918e22ca41bc7e1106d440e1ec87ac90bb234442e51018cda07fa442c8951103235c440482391a6208a441c89f11091f6e3ed8882a1ff217446888aaa1fb06fc0e180e0917f22fc38a48d58c3e188437048c18c2e186437048bf91aa235c45f47dd8fba230287dc3d30835431e1cf90c6a1f30df487bc3c1056943d61198272a1e70edc15a50f18966171a877c3db0d7e1eba876c2091da543ae02a808900160382874c05d01c1436e1ef90da90031f743ff81008fbf1f7c40050e781ba0752872c13103a520d64698834a1c714b42aa50e18612437e11983d7078d437614483af06b1436e1818358a1b306fc0b181d28dcf191421d46e5882a0ea2073c6e50c3a1b9a072c0e5001e039a86bc8e1081e215e3f088569063230c418482d91ae20b286ac1290029434e0df81d4a1a3015407050cf909a433646b880ea197237c40bc89f102d432646b88d4a18f0f4420d44178826105646a88d710990ea620b83a9082917f60de85db07c607222fdc4b109c916962fe85a50bf543161c483df0829) (ReplayFast.packedGroup 6 0x1e9a8e4d283063e11547639289006203ac93280851d8a003c8c291c922de3b344549270a5133b1c18f845500623e94762918510d221c428485050e0612dc9428ecc9f4b493c7634e31887a19043228e310a7a3e92942c64108794a0e18f81a52505189e3138674a507060c2bc84551d8e3b1493c918510d62224939d24f0b1949c631287030ce9497e3868ed4a247448c75e524d86be05f2891c31f091637ac764831f00b611547639123249a22749328ecb1b7a2334261885f10e21414927c5f11da949360d5853b1c1d448e18f84811d8537ae76582131d812e4e42d916f23092d6e2028a9b8bda434a4dfce0f1d82065476448cd8046497a18fc31f119a37ac7398b93137d2a1e5438a9b029a2d6a543c151029e2a1a5c9cb9302a2053c5ac912315313e6e1d9837c800f001c0674deba49e37ac3c88f9aa43700c48e2c63b08713e6e760924f24ee37ac18f88cd1ce63b1c94191c523b23b441a28e0f030e486a7c7c0f71d7d38062758da98b7a1822467c6510cb23e3a18fc8cf035e06b47008da91f361e2c18f4f9b835e00ac7cd8e0302223b049268eca9f3706bc7608ecb04263af2749c5511f353a3e74785491d2549361128ebea2f721ac444858ca2470ff40e74e019d8e38049424e05962e055c57f4e0380b20222700cda9005649c26ffc66703fe00546f6c30f026537ae93b924c91af235c7bd8f69041e3dc26d4c8cd1d8e49cc46781ad250a49dc8918da91bfe37b46f58e0122f6380c3c5853f1c0945ee028917aa24736f476388cd24e6233c0d6928524ca49dc7618e730126008c261804b1726253c03e807722462a640aa8ec50f9e1f6442d886f24b54a1e3078430a50b49dc941cec508ae3b0a003c7f7000d4a06011864f24be473c223527d8b7a18128bdc02324be193c8bd527b80b2234a467d2771d8e49cc467927a9f23152c2a68f909f0b21c442f48cf919e016c4618f851f0611b47ca5273a4e649f40d681af238a0c7e1a28b35063e3b02891c1d10b76448a18fce0f063e3b4293fc5e703a149f693b927324f723345c992799d8a3b242a58e72a4ef016c226527580b6230a939c03124e3493c937c63b0875448e0e781d107760ef42de8133224549b62f681d6a49b4934763524f9d8e49b402d924ea4db3b1c226924ea4d712cc050526998da171a87cc3fb21f1499e2618430a4b710c43078444919b499c02b88cd001a05f40bc83fd24b600ac018926aa4cf496c466802b24ce3b1a92dc05724b6230c4668031001a3b1c46781a702f205f41fe90d30bce168a92dd26900ae2334006817d02f20ff476380310056496c935cec721a616cc2de84e717163b0c2618dbca4d33b1c46680310056496c933c07d129e49966f780f11b79496e02b844d1f03496c7c7846d1f013e1623b846b1f09233602b88cd0116069476052638cca1142930c7110dfe3e7a466d1c11d8e233402b844d1d9237bc9268ec5009a2e4c2a48ed30cba02241b880eb1d7a461410588691d7e1fdc0888dbd0126033c13c82811d9e224438f91f8919b015c22691c1119a3b247628ecb172615241098ed306e23af292fc4c322cd49763ce87390f35496e23084571f09494e3208438a49f3b2c2308ec4a49b3b2422f8ec4a48f0bac341521b863e268a90bc129232a05f48aac3fd21cf179c86950db8cb64472466c8cd1f1a11847ca48d791ae3dd41058f6c91af084c1128f6691a70a5c468c66703f9233e4678f8d08ae3e0a467c46b08be3e02466c47708be3e3a463c66d08a1230e32f8450914f018c92948a58caa1b2a3b1c0510ec5227e02f924e913b00ac926489380aa491a448c65b2435223e3799216911b455426641cb837a072a445c38121b507260de81c8838f06f40e348598802439a3ddc79f0f751ede3cf87b68f6b1e7c3da47b98f3e1ee240cc8591031200e42c88029097227c44e47d990961f623fcc84b0ff11fa642587e88faf224c3eb487d9126222a436c89310d91fc644987f090eb230c43a47ff91861ffa410c8cd1041211e46988468fab234c3ea487391a621ca424c8d7109120e646b883890e3231c43e44af91a212ba3f6c8d10fd91f3e46787ce8c6b229c31a4615914a18522d8c8910b61212644685b0908f223c2d844af90e212ba1d8c8490761211642283b09087211c1d847d590860ec2003c7d5000d1f3e3e780068faf1f5c00347d98fb2001a92cc665089547be02691eea36b06bc8da51e988ce47a28c2c053230943ee1fa90fa89070194241513780c644da89dc661227504ce0e0813283a306fc0e841d7837e075a0e7c1bf039d0dc60318370a3b7018c8ed51f380be47ca3bcc3ff0ef1442e033910aa1df174c877525789b610e292ac3c1077a0dd2929c17b01b207e2928c15b0029493e0858088a49b0444042524b81a20052924c6110d9509de19683c684e309c41db8276a48f042c04252458dda19d2921c10b23a5490604980cea47f016c8f8c665089d45ee8e78444a27f19048f850e187f64382152c12f02f90a7e02c917b0cce0a7c152913ea47b01648f1481f9096207a91dc1ad005a48da91cc4b309d544fe0ff835d86ba0f1a465c031092e4702403c5e9227d1d863b088cb100d48de02c808aa22f021400580e286e30dc488b52358fa2219a1b3c367246719ac0fd523183fe07f41ae91208abf19a42af522f8a82)) (q (ReplayFast.packedGroup 6 0x17c15853398cc6051a99bd0c90f7118162f28604a66b081c7d753338a3e182a998c3a5083d4c261e982e126110d5e0f883568b13182c28f8588a65f1744986532d8bc6164c303532ba4fa13aa994c6c9117d4c9e1d2808ea64b1ad43d65323866200e40f55301823e048c136805526014c8605a8272917f22fc3dc48d58cc6235298fc3f30736106a98ec5e721b1210e18181f110864c6e4188284a6330fcc1cd841ea62f0fbc1f88a76a6170f54985530588024c1298ac3f10f6e432c0e5530f8cd2112a2c4d2f316ce4c3c1e982ed24262eac98785d105da145428d808f07a62e543d587ad0d7610d45ce8429261a0e943c1878f174a16243ae9064a61f17449874589972a16244e953138742023a987d30f07a24c463a787aaa61f4bcc5b3888d17560f5428d851525e617443d587ad0c7e1b04310888d173a187421a930d0efa4c3c5d2875d172a10a42be9064a61f0f542e887ab0f5a18fc3c7878b011e045c0f391aaa61b178c2c88606a6170b9c984c3f508414c1e3ae87b6a60b0364873530381b20ac296ec8c125b94c06017808aa5ff12d42e352fd86ca074a97dc03903c94be61cd808ea5ef05243aa8376a5eb18f40f352f387e60e6c1ea841ea5e3019422652ef87e60e6420f41018146032c15e81cb02024bb63ff8814a32b067c8ca52eb8c7a4ba601781e8a4eb123493a52e78066051286ac05d21a94b962f287c0854f017c153520b8c3e482a971c71d0d054b8601a81e8a5bf191c0f352dd8cb61a0a8b2c63b22c94b3632492cca58f00e496352db8bd6434a39ec73d06294b66324803d2511464e01c833723250cf601c8647067a07aa96bc037086d4b56324803d08794b4e348823ca5a3171c967c12d0a694b3601e843a8abb15742ab85c6a4af18ec2489256a59700f494552c980761b9a92bc03724ad4b1e31e86cf866207aa366c0672259184e36686130d9d4b160329124a58718cc21851b38cbe46ca933c63324cd4b0639484910d054afe2588694a57b197c34152bb86120dda95cc06724614ade08a872905fd46ce24291b2a56b018c94552b3a56248c430b81eb03d20c9c1299121078e0d840fc52b184b60cbc0f2512784a60f1a20cc2990832449a957c01701da4aaa956c6550092005c07d92a908894aae02191ef2553219403a4267865e099a953c1a722d14a9622b9184a547128401791c0a543191c0f549bf937e022294fc30907f60dda94ec5b30ae14a6e1eb90f4a533057c099529780ae06940455295805e016494552938c7a07a2948c19f01094a3e02b808884cf099c0f2528d8a96117c223528b8cc218f4944c1ff03fa07ac87081e8a50b19240f55273893e49963948682a49f19240f4523d84ba07a2911c1270126007c911523580ae06940425223a46a441a90bc02f03c9472601880888fb31f6443784489d27016404248d180b64822277c03109320222274c4e90b6e13ba153c2a711a13a3e747854b1d25459e1fe8376a20f01449114def8e8e188a18fc31f1bdd3e4601184c31da13e3e2fb8847112d3b46283887b10f221748b7925a9d9b01348f7827f23f539ce184833e974719ac0fe45098476188a282c75108790c7e883804d1d8e141402c831f0a122e8c91e84551d923b4c2508497035e195c7658ec3088a18a4433916f10ba22a446686751b7a1c4444e8ebe9c63473c8f74ba38a12441c0268ec70a0a0c7c02c84551d823b2425084971d963b0c3278629088a08948b78ebf1152234c33a86f71d9d26fe2d080848a13441c21f831f0af2142421384a3174626fc29c8ed09747441c21f831f0af2142421384a30a0a3b1c02c84551f1e4994469889d1d9e060c8f7886b0a762224707819f24f216343408503174926fe18f8505220e10fc76380590af2013422a8ec1249e26fc76983711c6249e47398083031e273a4dfcec10af215248bd8183031e26fc5d18e729c63182c4ae4ba3a42e2e8a284c509063e3b0c24c8eca8a1315e4883804d1d8e10fc2828059063e1154338864f09461114018886922de21c4454927122ce14240759265010a3b3427181ab1c611426763831f08aa142428280591d8e1c4437b8f90a2cf193c026844522de22a4938803122ce499476684e32509459e8b382251d81459e327804d088a21a443891670dee14269278508a2cf01647c8cecf11a63afa746cf911d19441e8838ec4a1ff43fc33a51078a0a01648864fa587ee1082282cebd0a0a0c7c7d284a109323afc7618ec90a72082c7608ed18f1a3b427d2cfa5041e3b2a7d2c5051d7d38ce3168093004609140539107086137ae1078f94919f13048b345059bde3af44678deb063e12847648ec7063e11548c2886b1112472471988670fda12342508fa50a0a04446de80930046130c0524fa5a4ca00ac44e801100ae39cc93c924f0b1a063c0c485391d82383c0a183351da11416763831f08aa46144348871239238cc7d28505096e130c2608dbd1d9a497e13291ac9c6711542508ec9230a21ac44481831c66067c739854b24e538ce927858d0a7214ec2a48e330efe38d28e4c4991d85448e2e786029bd70c7c467848d1d89233e6f59123063e3b1c8e48ebd08aa233c762918522de22a47658ec30c52497c33a51c9892e3b228bdd1d70a9245ea46ac8d50ef937ae75e831f224615e425188cf1bd6472476552838ba2) (ReplayFast.packedGroup 6 0x3082a12cc4d05a20b3415c82230482308c9ff940317da4ff49e381c10386141c43c916f088a192c32a9425225e31d4a108c68a84b3134120823f2806308c5f693fd278e17142dc84e7241e5094a13cc7519624b1c6135425878a0ee41df8185141a28d45278717083a0ab4a0dd1db187d4ff65f78bcb19a2331c9fe84630b8a07042dc81c3043231c489784e7094e28fa9fec1c10386130c65d912f275b08646385221808a061403a87e501531fb40544beda80631649fe93c717da18dc344917d0786170c462876917eb1d1c3a14beda7fa308c2df85c3225a2fb4910879123c615c49d688c297db44943408c4d1846506c89284890b8a16e489684e7077216fc1df841d0c062fb41118cab1962329c65a8cad09861bfc2f88ba097db16e42df860317d62fc45f28bed17ea1bfc20585f11711506e89285c5184616e489684e7189a2ec45e38bcd17861bfc261868117820ee41df8bd3083a102c5be540f98d2065c63753fda8362ef4a078c4d0382070c10593bd178244bc963879127f94fee9fd8bb4a84318dc1e185c30d12188c3c687870e85506ea078c4d0382070c1068223277a320489792c70f2250666418c190a763222a0bc623282b1d1c3d5540fa80631345e5820d1915308ea018c2318b1501e1118caea787123c21a4c23a80e31349e383c5077218dc39193c304da308ca0781c3038244bc5e1868309362f2429c8bcf067a14ec5da540f979a070c0e0912f078a0efc33093c1177a0ab401c827d27fa1e44a0a53fd976a2f0c9fdc53b17914f2600b801d17cd308e0e181c107720f149e1826d225e31346288223189e1e343c892c71846317a9e1d3c7189a5064a0793fd280e4f1ca0c940f28364fec3918637078a0efc9e193dd05594f0ea0393c70e4631349e493c328414fee288941727f5507ea0f942312420afc4a5542385760b24493541f923a507c49853fb989a4fec1e283bf05624f1c3919421a84244cc9e25421923a0b44498541b877216e4a0d87aaa83f0b544954c238a7e14e4611541ba78e5064a079407189a0f141df941b27860ab4a08878d283b08641118c68a8370464a0d849b0b7e4f1c39185b90c0e149aa0dd3c70e4618dc360861d0d05506631b84d9092210d2a07d407278e503c62654178a2243f2a07cbc3179a18dc1e283bf281e504415694170d5e4b1c5e7853f1769505e3919411177a09f4a0acbc107720efc5e9841d0dfa102c584541387720f0c97a93c100720d0aa08c3b90786198497a93c103fe1d3c01c83970685503e1dc85b91776085c5e0940d8f1a1eaaa03d3c70d121c64a039404a817502c233845d1971502e65b84731989502600d801717bd501e32d83b90b7e0efc2dc86e10f561dfc3e05405a80631628fec09323f950063209400a80731341138bb8a803136421a53ff81fe03e45f553fd81f22f6a9fdc0f301f22f529fcc12321f93b3604980ef1d994fde02691fc888f012422353f5838200e409f53f38d1245f29f8c20918cd4fbe1b28181244215b29f6c1c1027d4fae95491c2a7d307040df856102f14f9e0f0826ca7cb01240238045192e31fc9108c328d9f08a41108c930d9e319a9f1c641091e4f8626c8438a7bf0a0463f53dd8cc21a0a9edc7230d054f661dc85b90f161eaa9ebc6470d5d4f5604980ef014d333e629845b18b1330e6678cc308f23312667c46308ce333a719c4c71c65218645a886108614f4e9e9803d00622eea9e9cbc3005e31aa9e8c36523714f3e0e081bf030606440c28c69185e0d940bb53cd8bb60eaa9e5c03b182d4f269e18118a78f0ee42dc87aca78b4f1413f827b19194f162e285bf0b72170c5fe827d18154f0e0e181bf01d14f060e081c300294efe1f18410a77b4ef4101821917794ef6632820d17754eee9dd821b041e31929ddcc710406322a0e3c14f038d4ee633693b780ce4b62357c33303cd1a8e35186af0c45214641e885082e705bc0b98014a76b1ab43508622a7671d2c3a98622a7630b3c0368104a75f0ff42f5817503a52e1e2eb85d9170d4eb625684a50cbe114a9d5c3fd02c6073a9d4c5eb02ca07429d3c5eb02ca074a9d2c3fd02e2073a401c80311414e8e167807102090eae0e58251901e17da126c251075609329d0d0571b16117483c539f8e3247929cec45708de358a2d7c52d0afe151225cc5af0972150a9cdc40305671db42f487c0855f0acc1de82aea73319143c953978db64e5620187c2a727174490a53918b3e4cca9c7c5d10f594e362f18606a7170fd417c5389805a02229c3c3d525dd4e161ea87aca70716d42b8538187a20e7c20f537f80be07e29bec6c926f70fc42f087b8a6f31454305537787f2107a20dc3f505ce106a9bac64303d1431e1fa90c6a6e71cfc29a537191b61eea88fc0c5223d4dbe1d0841ea6db018c0fc536b8c86079a9b4c76f0f8120ce40b8832a6cf0b440ed824b075e0c929b2c3f505d21082863c2e7218d4d8e2908ec6a6c31b6c89a535f8b3e182a9aec5ab0a894d6e0fa9196a6b30f943db535785de484a9aac5d107b617941ff87ad0f821f0c3549338a6830f6c9a051238a2a448a055c0b101554d4e1c682db081d4d4636487b8815702ac00a534f8b7a13aa9a6c4e72697190421d534987b64d1e2e887aaa68b17943035343907a204a9a0c5d126494cfe33381faa67b1b6c20182ad2677))) (q (q (ReplayFast.packedGroup 6 0x2f9e64f820d191924ce8678410925f0f141df80a900be0ab402a81bf125e048c072492f8152017c02a8bb90e462dda431c51d01c9111e64e8469192d0476643811d0e4e1c8c0548be110c6111c497811915c2016c5f3492f815200244998bb9125e3162499cae100b602340d78bd6925f11d423e8227192a4f8c64d4863877e16fc3e183c50562146428e894918ba2fe4431827f1899218e49788631265111e1e283bf056231345fc8bdb18ba31641078ecd1896214c629411d98aa047422382eb180b2fe45ed80f11211111e08e8c0517aa321c08e87250dd6111c5fc8c5d18960a045074c8997f22f6c6298c5d1896024c32a804d23fd111e075805910a6158c5ed8bf918a62f9c2238c5097ab046c5ea485380ce44e2413c82710a52f565ea890897d731d41108cda97ab2f545f580ed01e22f1a5f5cbb101ea2faa602c6b505e92f565d98bd501f6301208ecc87078a0efc0548be10562322402c806300ce0d9c08e8cb7125a0b044a44cb78b7e170c2bb8c33192e328c2a8895a99130f1464383bf05622f846448ca7823a329a644c3c5190e0efc1588be10152322403b8ca7989a4f144964c89823e02a404686811905321e38b871b01525014641c05918db313462c820f1895308e1df83c3074e1e241be4b7796ee31fc1138c8a96ef083410a8c9c96232c445bb82c118fe07c45ae4c218f1e1eaa60fc5bf0b72182260ec2231901306632d9420897b12f44244bed8d12199c1df83c30c6e50848be876906ed2fa631b868297c302a46268bdb01de03e45fc805517712f5e5f08bd708b611c46624be1996e32ec2328cb897af2f846634ae18c8200c424993e0815302a49e0802f15c22f5c6264be7999e31425f0c45919a92b865708c5897af086c62340038986000a570c0a90b7231341dc940d10f707040e18015005e311c10b8c4e90c71f2c631460f8d12477a2b1c1c1038600c400a4447809a3e42054cc4d078a0efc0e181bf184602a45e393ff088e334c2b182ad190e03a413e811d1259158e6268c2328062fb49fe8661088e0f141df81fd27f20ac2223cc2301522f1c9e38c4d28062fb49fe81c103861c5c10682190446321c7638cab225e31b2054c447015207040e19409225e4f22054c44717da02a45f48463189a308c9ff93c728064ff41dc85b90ac6192c32a865717e245445f94563809211141068219044621bc5f08bdf17ca1fa496391db00ea2f5c0c28bd88153111c05484b7189a500c6118bed27fa4f1c261860f196e118c431920f041a08641118c830ac631aa431cc4d2806308c5f693fd0152130c3078863088e32dc23193c7078a0ee41368a570e2e08341118c830ac7329c96391db0ac5218e62687131981183e2238c4d184602a425b940317da4ff49e383c503820ee40e1912f04da483c3078a570dfe086463a460f8386070489785c50b7e16e42e1860f043249a2307c4b7241e0efc2df87c30386070489784630c1e090463a8c7d14b21ecc9de941d23c631ea307c68115ad111e05484b7189a500c6118bed27fa4f1c1e281c1077216fc1df81c3037e2ec407e84c3178644bc1368bbb241e09045e68925023a2f4c3e180e915de0ab43d98bd1042e478c5e040a9a78e3134a018c2317da4ff42e281c10b72070c0548bb1088e2eec89784e71786218c307400388ae008c2838f9110f6000c3f680a690e3082c5e048638e2e2e743898bd28c1f2f1422b802301fa070c0df8bcd0dfe19547669427176621ec43c80e910ba22dc13c92490861111e62680a917622fb45e2940318464ff41e283b90b7e170c0ec824104da085c9de8bc123b6478c5db857717a2154457440a9989a500c6118bed27fa02a49ec8cc28153313461193ff28062fb49fe81c1038602a45f48049041a08641118be117be2f948978c6d27922f9c3758ed08153313410c8871002e313461193ff28062fb49fe85c5078a07041dc85bf0b72170c0e180a904da49a40248223277a5074a1491db23c621bc617857718f61fa42a8807515c24f3c00a93cb22d502a64388c4d18464ffca018bed27fa02a400b820d0446321465491db258e30e49108c208153308c4388017189a4ffc22380a910cd111e6118871189a4ffca018bed27fa4f1c11180490386070489780170c1e111c4319185088a4a1c6414863a58e01240e181c1225e476c63686eb0e2e3e442b1ccbd183e30dc0c292ac888f4b1c02481c3038244bc43187e900ea083422391db23c6307461b91c3197d111e0c181c1037e30640c28193186232242b18179191e151c32b8446983b01248f18c1c98db44ec3c884a4983b3b4422287130cae3392307c049038607048978017194e08346408c6d0fca21ec03a860f10be1fbc9ea8c01054e509c658460f8306070c0e0912f194e06fc218860f088e4fd42a38c1d02f2061461a4c6d90ba496a438cc4d18464ffc9e3940317da4ff431b85c5038216e40e1823f048231b43f187e722de21c4a159429225e139c90781c3038244bc66f94278dfe141a66fccbd284e32c429f86af19bd50a62e285bf0b72170c9348c69009250a48ed91e3185e470c63d542b84463132a14d18518c931b66268c2328062fb49fe8c6d0092011c0228c851872476ca12c223195131b66268241002e308c9ff940317da4ff403a820d044650946428c6d1952476c9638c39030a) (ReplayFast.packedGroup 6 0x1e143c58c6d0f8a2f441a08bcf17a62f343d9831d1691320e62b811d0d5e30dc2df83bf1906308c65587250f0a31b465987c5196a31046584c8398ae04743578c370b7e0efc10e8bd71d8e1c943c28c6d0f8a31ec63e8c7518831ecc37d8baa986f31045dd8bbd040a2f02357c11d0d5e1e4461b46af877216e432186ae8ac7070c2b146af84be1aba62fc0e90235307e01d93ec980f307c6038bca986f30dc5dc4c5798ae126c6328c5f023a2f5c61183b90b72308262fcc570936304e63283b90b72190c12f8c130d5f1abc3d54c579906319462b864319be097c01c8c5f0f221e2ca094c5f838607048978c5118b230541148c4f0d5e317a62bcc5718c9320e632800919be320c62bcc370f22315a641cc650012337c24d8c36990330241108bfa98db199c14b91e098d330f41108c2e98cb04745dc4c13989e08a462c4c05980a304a62bcba11883310410e821118c93106640820718d130de623822118b1308e657822118d12f5e1148bd6983f307c645820718e1307e10a822118c9304e65782151901301e5de82091775301611482111915300e10f822917752f5e5e5821d18e12e86392866117d121ee0e181bf052a037a2b1c265017109ae321826b03d1047643d8c03023a015c0df872517ae0dc4330856317d231442508ba118ae465429d8c14823b300c43d8c05023a301c5ebcbd71895301e5fc802d03820ee41df83c300b219840ff83770efe0d040a24c05823a0efc1e18c0317ae312c02c86610ac607fc1bb8785184521ee5eb8c4b00b2047443d8c4c97af0474627820b040a2f5a601c11d189e316410f822517af311c5fc8c4c823b04740d581af17ae158c6114bd7823a06940d7805500b2016c5eb8c6d19ca2fe46234bd78b7e170c2b783c5077e0f0c60c8787056a0df45eb8c4b180a300c6658cc9198a0a041a9854d1601301662e81bf180a301c607854b06a62d92602c2811c0a29e25ebc5bf078a0efc15a85c30ade30ec5fb8c31187230fc621854905022c5a08ec11d17ae3014004805900ae30c4619820f040630f461792c7084a32546098c410a7e30da602cbd7015200ac9e04bd797f204740e081bf185a015c0bc817706d20d946238bd719c92fe60178cde97af16fc2e18ba117f21e442b64ba18b7e170c24684a10ad904766418009005602a45eb86890c3a00b40178031193204742e285b909ce2f6c6288c55183e130c62e83b90b721eac63186fb174217c43c78c56823b02a41dc8725023a4d946444bd79906002401580a9005a00c41dc81c3037e2f5c64c8c85023a0bcc9b28c5501be3012642c5c5006216e4015802d001202a464c84e71909326608b8c990119305e39286370d812fe6392863725792f5e6418009005a00bc0188bd7182e2fe498481fd011a311c61184a119c92fe60468455001200ac054802d0062047417e827917b6308c24584a1093a314c62c90fd18aa01443278bf901e247f262fc53f18bd305e5eb8c83005a00ac01780310012326c08e8c1699374c240468c2309423b441cd81f8982f02346418009005602a460b82fc99331274611ccbb18ad305e641802d005e00c40048149077e0f0c33d8c1718460e9c0fb837c98470ee41e1874f068d305e8f18789182d2f5e6418009005602a4018811700fe0bb417182f1184632640a483bf07861e343c787830e9e2f5c1d34c99877216e43d54bd786fa19b462c8bd718aa314c5ed8c5718a201442a592809847320c016802f006200240a483b9078607f45f48c990c7e0d1c6118c17982e506264cc3b90b72505a641cc83278132260fe8ed0990b0ee42dc86c10c7e1eaa641cc99011a115464288931936016464183c5077e3b443928c19056a0be41328c5500b601646448bdb01e22fe264cc05b00b232144498c831936044464c8ed1988e3396625820918b132660758c190f22315c62a8c5308be3222642cc83193632149e0805500b2016c64c8ce50f2205242df85c30ade4fb4a0c8203063d339660c805b00b201543c38ce4990b320c64d856302920f142df83bf0b86015402c805b0556326460c87870aee0c7c6728203278a321465f8c8e99cb16fc0a485c30aee0efc1e282ab17fe325c63f8c9f19460a0465fc551162d32669dd8c9d27e231fa641cc9b0c86337c0f4826b015201646418c9518d91b8e33186e2992b12649a54c8384d602a402a83bf078a01641558be1192a320c60c8ce5278a01e44964c83990602a264ac5c50b72139c054805b17c232645f18c95197e325a672c3c507724c040464c9b9936044c08b80a900b20ee42dc940d18d932ee60a853b18a1326e570808d010a115424e849f090e010402a805927da506460b864319be07a41358c9b1976309429d8cd4993719441078bff17c6326c64b92231835305e60b8ce50a7631bc1048cd499cb31ac1048cba982f30941048c1699bf097c9ba4cd38c7a49923f3c729022e1492052c0a50fde1f9a667c645278533060e081c300ce0052497c295125d32fe261845712aa01e45c54cb9a3b619842df85c300ce478c2278453091215c265bc5e10395324600480e8990f3e14218492f838606fc648411d838606fc08e892f190e0a54648c05f01d1321e497811d0e4a321c0858c90990f04744978725190e32465dc8c59042a312a643c05521f924be08e8c87125d3236652820d1921)) (q (ReplayFast.packedGroup 6 0x2f048ed811d042e2f045e98bb70b7e0efc2dc85c30f221e343c3857117922f3c5e887c10a9a0d2c3918717178e180c5e685f10f662eba1a5c11d179215345e985bf0b722fa41a584dd178d0d2e24885391785068608e814b0cc216fc2e181a118ce50748ed8c2f0f221e343c3857118de31e463d854d06962fa427184910a7231aa271cc6f18fa16fc2dc8ec709bb180c38985f117590d2e6378c7d0b7e16e439186811d8e180c23c85f11731068610e821919260d2c0d08371878a0efc1b3933b23c506861a58ca5193e476c61986610c6e0f0c2e18ca319721e3432987b3192e32843a185510e6e18c40d0434b8cc250820d0c75f0d0a188a0a5d3bd18fe319c1038bbe819b316c43d81a1019a052c62382071895052e1dc85b90f5618dc12f874f03cd03360d080cd09ba0d2c0a58067197232c410e8c8518e90d2e26e80cd03421d543c3877f0da2337c12f80092825052e06684dd199204743578ba10296335c2e2892f0b7216fc2e18c0b08aa06841a5940918ea0dc410e818d283632c226ec66111a60a5c0318bed03f50dc60218bf119c203b495491d68697337c01c8bd50012475466b8c270a7632f2066c0cd19be002464240cd8cc22e8449781a1019a0dc43c3834b00ce479c462434b88aa1abc08e85c50b7e16e42e1814b176208745fd940f1765033636187251742115449781a10d5e04742e285bf077e16e42e187c5019a31bc5fd8c7b00860d2c2b6814b24d22f7c2a480ed01262e945d386c924210d2e63d83bf0b7e1b0c3e286610b8606fc03388c508a633042b8816b27a2503c4ea87b318f903361df85bf0d861f1439286611742068435785c3037e08740668067118a12142298cc10ae205ac9e88cb31956310465a40cd834208745d08455125e1abc08e81c10b7e170c0df856d0296033403191db02f230046548be503064aba066c11d0d5e2e840a585c30b7e15b40d0821d077e1b0c3e2834b08aa24bc5d880cd198a332c61c8ccd0a9a06343d98b6d073a275a066c6af034224bc5d08455043a04740a58bb10f1a006c1a584dd0ac601b406644dd981e30445fb8c0d0f661cdc3b140cd8296006c22a80cd0ac5052e0e1826509ba0454252803709c60302066d1ef10d21fdc433804900362f6c04987d1019a052c616456388aa4abc95580eb17b613761328563017e00dc26e84a486972e8422a8661125e0684357834b118a07fc0fd800900c60a5c66f86570da226c466c8c7b181e310c665818d00364abc9558bf301d6158a4d8c3b90b7226c25d9d269255e2f7a5d8cc35180232a46568be5031a4aba368cc7519c208743c38cb08caf24bc2e285bf0696231433081fb052e07fc0048cdf00c601045d08455034218dc35783bf0b72170c3aa87c50cae302c66b8c75187e33240c691e9003621bc3f4807501d603b42b18bf08caf19841a581ff00c6010446286570f661d6462286530eaa0d3c66691c310ce32d433083c30b861e343a18c7d19c6188c31886851145195e2df85c30ade1b4432b8cc50a9a2e9a368c5bf0b8615bc61d8c390a922e9a32bc551174d068631b811d0786170c0d0892f174219845d9845517621e1c8ed878d17a22edc3a18bd300962ed41a588c503f62f1460c82790cae470c3118bcd10d21a143d988b90da12ed608e8bb10f0e2f440d0878d179e1cdc1df85bf0f822f4c8ed8bb70d5e170c2b88ba108aa2f245f5806718322f145e687b30ec52ec60d08ba1023a1abc5e485c50b7e0efc2dc85c317962edc031837123aa2f443e28bcd17d615b423f848519822f0c5e3853b176a00cc5d884e717a6130c3d98b9e97d719842298bc50a9247545e68ba70f662f4a5e5c11d1782068433086af17920ee42df83c30b8605245e5834b07060d3c46281ff17a22f142b780090efe152c66f834116852f2e0a481a1023a1abc5e485bf0b862f2c4628bc50ade152c5b24bcb82920ee41df85b907860ddc4d8c77f0f55068608e86af17922ef40d08bcb176a26c45e08c37040a337c29d93d293632edc5da8bc903122ef42df83bf0786170c3c3857106fa2f441a9854d036626c25e5c11d03422edc5de86af179216fc1df83c30b862f5c61b87870ae20df45e883530a9a2d920d0c11d1796068461b8bd78072337a0d0c11d0d5e2f243c381a117ae2fac5e1878d0a722f3a5f5c1c100760e5c09e4bd78b7e170c0df911502f601942b64bcb823a0ee42dc8bcb17aa503461b4bd5807a337a5e5c11d1786047435793fa90f7316c609811d177204746038bd510f6002402f8c81179603ac076856317dd2f2e3578bcb023a301c5eb8c6917aa335443d8067198e119c02f8c8118e2006c0c692ab17d6300e38d8c6c90f71abc5e5811d180e2f5c6348bd518e2006c66a818d008a16fc2e191e319ba15c443d8c030fc601d422a8467118e331a601d16f23d244346634005800a056243dc11d180e2f54075887b190203b407a8bef19a2099426e80be97af07042df85c3037e018c1b893ee97ab08846234bcb823a2f545e58bd718452f2e5e08c0317952f563218cdf04be00e40f383b907861d3c1a146af823a0ee41e186af1906190c66f825f0072079c1a1878b180a24bc5ea4c05980a2f2c5de821317812f5662b8c8319be00d408e8bd4990b097ca084c838d5e04741dc85bf077e0f0c61b8c8317762f046018bcb0e4a) (q (ReplayFast.packedGroup 6 0x1ad443d46118d3e184434e4cc78d861caa662c6630ef9330e3b791b10f5532fe35b82708da3030c36986d0997b13dc9d14a9b880a17b454d4cbb877a09d265cc1ef018a0a0a65bc6b3229532d62da856e835306a40e94cb3a1960722658cbc925ee0722657d37b223e32da656c4030bda030c14e90d299571b7c36e8622995316cc9a74c8d85ca3232653c05f03f9329611b83c68ea30f5c0f187510681315e2f08c56994705849284ca180aa0222400c8011029327e0dd928f036932761f681ca9937070418590de99330a0c1d7835a990303746404c9783c204ec1a24c959c0e4dfc7d340bb83c202ea649c5ed21b1323e8678412991b1d7c3b586db226a100c1198c6a99171a241374a9ba236017c54d4c898c2e47e2642c06303f9320e07082b49903036c00a4c7f83a643940be4c7d8b421e72186c30d0e8531ee1a08343007207a2403c76d100d31e6185801498d70ab463582b098eb3cd476382091dbd31c628483c698df00d49494c6d80be478a635c05f03fd31a6340872a98cf1a043994c6581f6370262dc30d078d315e06581ca9897074c869805d01c53116867840c98870f5c19391269883004c0be4c3f8a4e3cfa61ec05903f130ee17d8efc987326c437180c2986f0c9c1e34c35846e4afa619c3fd078d30c611b8694985f00d491e4c2782ae177c0e44c258b821392611c393075130763118c1b982607dc1ba4c1984e209d411982fc98271da43b9862285130a24416884c98230c248b34c0f87ae0b940f1823304dd303605193b08dab1b5436c862282030fb40804c0b88ae3e4245fc79f228916a63e488be89c7127c27144b98b5212e2604c66d25713016026921098030fbc9a84bff87ee2dda4ebc5d713ad195e326865697fb0b1ca114bfb87aa4cc20e3c5df038d2fde0778e3297e7178498a4bf188c64ab25f7c63b25812fb6028928c804300849334beb825e49325e4c5e117912f1e1f58bc690f70f6443d402980524b0a5f3c06527d12f961ea937697c7197c8b24be180ae46525efc5d12689099e01a826697b70fdc87348598de6195413f86870d951a960df8858865b0cb435246858c8a1a125ecc03d249d2f4e1ea938e97a3126490d48c780ce231a0f6c03d03d92f3e1fb93a6979b173427c85f8979744a489f826c97930fc43db4bc78bba4c1a5e2c5e5235d2f0e2e785130c052f061e682d308190d3e2f090cd219207241a787b697771f2c2ec85f6976f05342fe4bb58db6030a5d9d14d03912ec61c383a8975f072c9768102975b177c0a781c8973316042d24b7785da10825b6c5f71623450c3db49d78af6438a45fc3e50d920b2445f49b18bda10143e0492f82c60ff41b9487b8e9e1ea23f4c3d507ee4cc23e2c76d0f2d1d8e35f914a8ebf100c36d87be8e6f1dac8f546d1880a17b406187c10dae47aa367c40524d91abe31f93f28d4b04ac39e42698c8609a40f44685807610f232bc6252489158e24c921e89c7198470185170d05111e02b8129033e05f21b8c0590cd64b62135c05d01d1052e31b93da823b16fc1df87c2819b23fc09b88e2808318a4218400798b603340208c6516ee09ac0d080a900ce0104632826b034202a408e8b7700be018c1e285bf077e170c0a58227198e30f4604800706e20ac466d857719ba09fc65f414b808231945bb826b034202a4031814a84d709ac64e822118cd09ae11393ac800f1a2402083c30b862ddc333811d226e052c1138219198e302461e8c71009203cc32181a101522fbc0048017012645f40f58331066630943a1812706ce09e4003414b808204742238c33192e32749f282210c9e319c2228643034221bc0548be117c61fa4004801700ea1b3c0c28c1a823b0474114822719250476a038c9c808318dc135865d00821a2438b91ec808304745dc84e30082327c1118cb0808304740a581a11772138c054834b00ce195c13585630081195ea128c968ac7115489d87230f0a330a020c655023a052c0d08bb909c6195c00b80a900822f84222886f0fd2158c03a465797c6088c5f2456382960684054811d1772138c1a5805f00ce09ac2b187851762088c0c58c3289c71e1c135c5630296068405480090c6e07ac08e8bb904d6328c111820d1966323c60c8661072e138a2b1c11d029606845dc80a900c601741a58c1917ce158c5ff820d17f9158e054805d077e018c1e282ab17c2158c9e293de8ac7046449644dd872e0e8c0bd426b823a052c0d08bb9015213746198bd90446083461a8c3118321984033805f187e09ac61c8bf71876119c76644dd89ba0f0c1df866106fa16fc32d87c5029618dc0d080a9001207ac08e8bb90cc20d2c32d8be7078a0efc156865f0f2219ec1d0934b191a502c3d98b1089bb052c0d080a900124a4c31b81eb023a2ee42df83bf0786170c135857109ba4b1c60c83330f821d0c31186a50d562fa496a839709c62f9c64687b30ac60184a0c820d06a6325c2a88b6c8ac70f141df82ad17c202a40348485194d138e1e283bf00be0ac40fd44dd8c6e052c0d080a9001207ac08e8bb9078a0efc1e185c306ee0d2c02f81fb05621a2431187490e850d2e1a58c1d18fd0d2e1068211192509ae0a581a101520024949863703d61e4431b83b90786170c3c587430686188c3528be90b424fd20d0c03504d5052e08e814b0cc206845df8bbb042e) (ReplayFast.packedGroup 6 0x3ce07980ef19d53e567ca941d1b8a03b4691541d81e203d4675541b80b650660178088a387203c0e44f959bea369c07d8cf084a3176c12881c89ef7028c4f44f6d805e328261bc32f186d34e669c8f7b1eda082411091c29ef734e4114821323853db669a82151ed134e669c8f6d040a08748e14f6d9f72081c6b44d399ef63db41088d3894eb29d47ca82090442351a7cacd37042a3daa53acf951b26081c7e34a6394c629d2a0bd4171b8a03e4691541781fa03fc6754c659de2319468d4fafa82e3e9c7d782291a7d505ea0b8d590426353aa0bc21504223f5aa0ac37f03715016185813902650dce02e805f06e5247648e9404a82731e41e3427b84fe09ec7725411909617e253aca6714ea0af448a5405a80a2abc167892a923b0b6448e540f80ba01540db4a63a81e298c163890ea81f0aec1698910a81b176c1f185f9101e072aa05c3ed2799502627f84fb16190d5e1f383568757176c1f183aaa80f212c2d2491d85820b3448e498d858e0b4c4c645538bae154a620c00f1881501616182b9124132be86490cd04660b8c1fd8cae96ef0fe45bb540387da2eb25bbc3d316ed0a1615c8284a7ff06fc0bb81d6a7fb208c12553d987d60b441e7879f27b10a161168284a7f71d143d547d586061f529fcc1db165d4fd631b863f0f294fc602e817882ef0db41e340df81be05da009c0132717101467282b302f9236e9de88da86db0db49c5485187be21429f7cdc11a3603b46f9524d801649329f6c00b0012038206fc0130022037a9f4c2051d8d4f960d993e3802200240a253e1862a0f1a9efc6bb27b71d343d4538b825e236e3a083148bbb0fac3ae85dd11b60d5a86bd0d7178d329e0ab8ca68457076c16e806d072208aa62bc2091b152bc61f585dc9053032c5d7482587de315a145c3fb051520860ed8af08ffb4e2c20f47df9daa093696f936b0f5108ae3fe824d104a20a441087df04561c349d847fd8e021c1c11587fd27614f66364822d10854f4e6ab8d5908ca354a082c4f702094f4609b85ae8fab08b41e787d4a38f187c8e3431990461f5418c824a8ec70f6c3b153cf87b650529e5c38118894f261ed83c6826304c42e353c789621b8a428c38110a14f1637a8ef4a787149c6fa53c18e7a4ef6009801101c54eee1e9931886b30e141ac53718d6a4c543d447bb86220dd2192c303064914ce299874286b70fac9b8835a8bbb17743dd53ad8d661e9a9d1c14f033149162e99244a71f149c6e252458d72479e3a687a69bdf174c8a587ab0d4e1ae46f7519187fa479a150c2a12489329e1f5875d23222f1a497d3ab02c6329c497537584da4da63218cb0a6cb07d4155535b861e0f1a9a8c63d03d54d3e14692548ffb20843fe4cb1805e07aa145d0cd219232c41e08cae850f0a2c1d68286a6871dd40b5920710a64512428c88b10a2103299dc3df082132be1f88cae984f0fa46135339807a4a1299ac2e9230d4cc6006801101094c56139826f006a4a828d7d1af1e0d4c1e2de84e6a60300d4019833ea5ef100496c52ed87ea4b62970c3f505d2441296cc3d926dd4b4e1fa8bfaa5870f3412552c19abe35543868d58a57b002409f52b987b248443d74647a2c2191a956c34300720d0205ec00f001202f2947d2110f514a362f083f103910d3e1f8834ea50f00ac70152818b4212b2936c647005e0cfa775c2ff1dd549a603182b4a4cf0f7c2065265a6860d52323c33f0c8e07a28c5c05523151eee3ae87ba82e305c40b68014a4b7494403182aa86a30fac2f08bc906a20722928c2b10556493e33381fe9a2f349c68c82091a2d493600480e2a493174c3d5524581364b4a8b5c5d322961a9c8b5523d879a104a910c813101a0662670c3fd19c1486e32392e1067d32c62f083f1219a432465843ff87fe4da2323c33f0c8e0d0a619c30918650ec662b8817076148461a0864318f547fe016813ea3fb0f9420951f983de0dd20bbc05d02ed47b61168248a3d71684340879ca3d3130401451e78bd605d40eb51df843e3eba653cca706ed475e31f86390e55470e6a08d31043e35227bac6d70f7d3d9e8718d1d1db208547834d338a5a2ece2ef8bb2916722cc7ba93351ab122ce699821504423d9a456c8b3115946be1048ed8a32b015402c82aa82cf059c9ad516b93624ce4061512787ae0c9c8934d339a66082469f516787ee107a3a9c3d70ea61aec3d45165801e07e28a8c6b50e5945361118227041a3ee26a1c20b1a8544de89b88128e9314bc3b38749061932ce1f885e119664dea8a2c5990ae544e622d8d7a86e70c241b95137901a066a893c259078d447e0e9805d21a5446e76b8df305023be288bc02b010d329e3358ca69d2b054474a510d8bbe0fc45e38157196538161f68e04a1fb43f410e82111d7943f668c82051a2d438e87182130422349a871cee30452346286ec329078d436602a9116a197166466c4f919f76353410e8f6e9f0b087c75e4ed180ae05f2719c05903fd381e80390030dda4012702c6c918ae432c9bd480990722022672c76f1361303e29c90268d631ac46074ce38afe438a670c77502ea0dda66ec5e122bd336e00481f899b348cc88581f900c615ca66bc3df0712104266acee9187a34ba668c30b068133362f680c31362074c86986c30eaa052406290dc9997174c664c3d926211a7e1ec8cb68d3b))))) (q (q (q (ReplayFast.packedGroup 6 0x144c05f8f7d0a3e144c05f820f1b7d3e4628c851f0a2602fc7be8f87043636f27c5c04d24493e1e02c94189f0700c421b4f7d8e4237027bbc6010ab9376e289851f0e421c6438e80bf1eee376c10c82231ba6377c9eb92829eef089c6e0444587424cd2000c457098218b4222800108613b663788687048e1a6a75ecd170442085475e4d9b8f962eec8ab933a9abf0f4c1778420917f1b2445f4d4d87c6176c8ad4abb957619743414d4387b217449884d3d87f21f02318c5e707ee074a0efc14d22be0e149104025804a18c40ef4aed80ae00b49024ad19f0e357c6c3424384862bb2566c455104219743c286831a860024566803115a251b40fe81ff1a9a304c391871d04764afc89e4ad195a2350c56680310f0e00f469e4d4d9a9a366c84484632139366e233847920fd35366cd8d9108be361a69ecf910422081469e4acd9a86002432e84550f0a35342278acd20fe414c23590889a9b350c410865d08aa1a0c56887850e5235340178ed928da3e0c10b8f769db3350c6a688210cba11543418729005e1e140048ad11db23df47c14f77a0163fdc22c8fe89db319742274d4d8cba11546a180090f0a3e1c6a6844f1abd350e410865d08aa1a0c3c28f771db23e4c3948f8b0f0e35346af946d1f2e350c7f44f9788e63f24106900a9abf414c23990889a9b208432e86830e522b446c38d5f2232082c6a64f939f2635e46cd846b1b213e4e7c9847908e6416a7c9d06708de42727c5c45508763e1e7c38d9b08ba419a7c3c45908ce35e27bbc7851db23ddc7a584591e412b36566906708ae4272566c43f08be2b327c1cf8b1f393df610282171f823eb27bbc65d08aa48747984ed99042115421d4c6f896213aa607c055010d2e2612e8bd896f709746374b398cb2460a568c7871e1d2186263802310c2223a566d05b08b241fa561d0fd1d823b641038d1c944751ac6cd4821957620847e1863b0c6e19f431e867f0f0e1dfc3c2887b250e49143d385d1159a2b0c5688a23071a2ce2568c2db09fa1f342c28f93213a402c7ce946b048e4adc295811719dd2b0e5618ae3157a1f342c2838d20792b0e2148ad1071a2b0c3e6858520cd2b4621484f50a424072566cb7b15722b4456685850852418c80f831d1f052dee5c4869916562dec0ed84fd26c52e265c4842916562dec0ed85851f2d2e2682f8f870b0a4fe255dcfc30cfe28cc3c2877f0f0e19fc31e86370c76208455d838d1712303c0ed92870f4e174456d4b89871a1f345c4903c9673076c6074abb95761f3443d92831671303e7be8f770a723de255dc87b250e491455d8b330d323e4a410cfc30c7618dc33e863d0cfe1e1c3bf878510412e26607904296eb1764a089358969705444454b3f822e0222410c87b250e49143d385d110422e245be8b3115a62dd421481db0b0a3e0a410ca4510420e341c38b4b164e2cfc2c2876f20ce1f2c5a64821a8e251cc2c28820a8e73df429c8f76a8e3407c7bc8b3f03b610a45724b3f88522cfa410c82116953f0e31b877f28d13f067e184591f814e261028d44a187354422c8d5292af176c3e385f922862f224a9d0c312a613cc4ab50c389fe13ec5c74f939f26430a4ecd3e32711270e4ec858513852c462ec8b10929b13f4281894ca8df045c047546d918e1dd4462546b9f3a087481e52bd80224af27c9d0b70a7241ca7c5cf9308b23e2aa34c3d50f5116be2e585d70b5e48b42fa5467829a0fa41285465874a47aa3eec2d524791c5638a87dd1135518e16a840ea8c30f5465b545f88061efaa2ec65f0895516e35392bea8b3017c899544987de2db29efd44908ea11a47ee515185de4542943c3db27bd2ffe08892868a670f4c5ff4313862614caa2bc3c5000e1a5c1dc827290870f9c4215367879e4d9a911c04d244551562bd8a4aa8530fac57c4fc58436080c7e2514da852453299bc5d9266e17da582c3e507c20f7c58254539ade11b46c94fb387660dda228c5a10b321142185c1390615350e6a18fb3041a35826a1c2231a852aae2ec85db0bae2aaaa05c0cb281551462ec85db1235513e1f18bac993b032c64e53ef80ca114205cc00f001202e2678d1c30bf103ce9f780f319e203e46d34faf8b0a3ebaa26c221040e3f12a25cd6108b6358aa24cfe308ba3fba81bd0372006355c1148fd4a86b50cca1a54478bb2456aa1acd6f286a364aa22cd591aa2116c6a95411a822237a588cb110bf14cde99b8894a8870eec1d98340a88316948ab83a8a87f04b409f40bb87ae09bc05d8272a87b1684255543b87ca22fa8c3c3d1230d026e04d83c6a87313ec27f8a3e9daf346c77a82151dad415623a9054986706fc6194faf8b0e23b26a4cd491f5d50de01b843aa86750cc82e845d210150d622d8d7ca86711a423a9046861714c41855431a86227e416389f2a8630b4c15e8a08a85f44a421a87d30c8a0d1281bd037044608946c950379ace089c81b542d8b0e25ea4dcc5870af626e2a15c3ed1609505e1ec93b30f5d2db62ec8b6c98cb505c632514d9ee63eb41038d569a9345346a4820f044a35026a4d14d1a92082c6b444e58ba61392a14d4291a8e080c69b5429843208347b5542782920942059c0b300294a6632192e886170c2c94c542587c6104a8d7d1af1d81508e27d8b70a8430d141a183d703d141de83b909b08d23622a0ec6410869) (ReplayFast.packedGroup 6 0x552c6888ea90322382aaa5d54b19fe062c727554b830e06146b25549a8ee35aaaa3c6232a32196c251554599020ac25edc3f70bce447c3188bdb037e0f545e99105083e0a3c5f5493392660722aa1c5e72a25323e1f182c7191e3272a2dc40121cd08ee11d945aaa8313fc2d2553f8b9a13ec6a6553d829e160412841cf880203640e7553b8ed61b7ca2f5153a2a61f02a9cc5d72a2914c6298816f0ae154de768800d254d54d63e594e8aa631f2ca98522da45a15129acc23329d60b8c15590f526b209b2a99c5e51a791fe63fc86caa1ab179c87390d503a548861f19221039154c61f28b6caa5f0d9461e47418cba1d04311552d8bca039a4bfc31b12fd54ae040807b002954a63d585b30e6e1f02a93c77502d64512a92c64f0c52116c33a5523848a029aa90c09700664352947c74f251d547e1ed93cf250e1eb4a8ec6a90c45454e3319152978b1dbc5e2551b80c21132a8cc6890cca188aa8bcf3d1bf603d469655158b9617da872c40521c9544e2e785150c11470e2ed91c30be90a5e333829706ba07eaa88c6450f5d1a2e34580990969543e2f4876d0f7932860868ca0a51700e4945511580c607341b79114aa1b543469084591a3d543623984671e21542e9a584eb086d2e8e5d1837703f1542637b8360a6770e0499d55078cc238ca4bfc187133a25fc0ab89a4a2f70124233917aaa0b04448e95365974e2c5c3648ba49f2f3e5c587530185be140c8ad437387f608cc18490e11936070ca2b9301002a0dcc9b2529b87820edc19f5285807a2f6494d9284aa0719744108682aa03024c6024f819f023b1a059c0ad016553fe73b8d1d030a384a572c2cd05b62b929acc64327e546de00691b6a5c71c8c3d44b8fa5c64d645c74ed7896e13cc9ac8b949a333b5c68c8d27041a3b8a68cc227041e3462a7ec8a110ae2794a7dc38d059a0ea2a7cc395253d53de16c83a8a9eb0b6c5d8535387964d4aa79c2d324794c0e1199302a9e303649d554418a060b7ca2054ef8eaa275aa76c0d9080253ae11982e3056153a61e5838f08214c0e200930287570eac8d3827f266d459e2f287bc84f7031413d41a98352459aa73c5ed229d22fe3e388bea6530b2c1f79328a9c31f1ca7054e585ba040e0368102a9c7176460054e187de22faa6fcee71eba0a046fd427b84f6446aa6ec51d18cd536e0a68cf0a91b1764a4654d5900617d2a69c2f329a5477e17392f89f730fc45d64beb97d60f1a46bc8d723be085c10d82031f71477ea6a820523bd5366340879a8ffb1ff404743b1837a1e7c1f883b08f7f0fe43df54d78dfa3cfa430c62d10c13dc63c8841c9ed3118423d8d6a89cf02d42734f099dee102c7844d359ed23dc41068d34a9ab3e9c1048fd687330e6487d543b8f9650eaa69c3f722093116622944ea9a340c480e845b2051533e7fd8fdf08b63faaa38c0d928e153361f187dca997088476a54c987c2104a38ac7150b49531e1db841aa98b416c83f845b2149530e40081caa983174c2734f8f81b22d6a5d9c14f1d11169e2d38bb2897712ec7c754bf85b635324a9c3f917f525364a984f9129952f62348d6c90eb21d444d54bb8b02203ca2754a188065282a5cc2cd2479455e8ab8410a96f028c6e75291880a0aca8f4d29123d152b61fc94aca96b433461354b38b663322a58c7291a7152be09b81de901f203c2fa54ad85e64412414c3ed105152ae1fe8163257552a61ed86b50f514c961ed9324a94f0bcc98954a59c46386aa51c6b52709528636d82b0a93f1e2c3c78d68a93b1d3ca4dc3d90685512ea25846908ea406aa4ccf011a3a11a4783549788ba349aa4acd1d1dfe1174780536f87ee4dbaa49c6810e6952461f79336a91f0f441d09376a91b13ec2fc5143a28617ca755c5511d55522e10d82031f8d3a7e74f8feca913178c2b752db87ee4b6aa43c39f230d22f617993268ff322f43fc80cea90b102c77754839dfe102c77654819fde11c47ee547f88024e9aa3ec45b1fc14d5e1e99356a8f73d0422d8f14a8f33f8422e8feca86750cc233847d08e64122a3bc45908ca35c2a3ac4711afd51ce78a8f2508ba3492678c5db07d233c2a38c40121a544e623a9138a8db225c2d2546b85ca4a6a222c3d10889511628d860aa0130f442104e9fa012154474f4361919a11b487f435d86c20d72346c6890d1a0ac2a0cc6170c3a1b02923c6610c76491c899541180b215a29f5c04527d54fe62f38606a7bf4f7ca224f7d8c5a3df29ebcdf71bea17c46fe4f1d9e3a39ec2a68f2e9e3b152c2a48e869c473c7470a85391c453c7629e853b1e394d8e7a08ef3044a3c129acc4f917154a4610d9290a62344a405a8bd8a5c713cc27e8b9ca56f086c10b8f06a52347a410f8fd2a3d340c410b8ffa9727115c5c991e8914b1bc434388a4a40b126431d8890998317446ed48ad807a33049dc46118c4a19d44568610a307120493b50fd8f662eaa844c6f70ce9418e0d7808aa087015c948501f890e045ca0d4c0b809a03c460548a786ca229a7bec0231ef9000645588a910ba45bc0004fc3a662050a7e0c11701193e5e5cb86c917293e4e32d92e29f231e2c1a1469b8d0e1bb434d481f903e07ca7bec4c7086115862b092f0990f4b3428692d48a1713043168c870a15376e1ea87aa9b7f144c28f871d017e37246ed851f0a2602fc6758f910a3e)) (q (ReplayFast.packedGroup 6 0x19242ba40ef803e089c7a8401f81ea3bec00f8f2f08fe1b347738203008f4b34769401f81ea3bec0238dfb1c4a03dc79e92570922373400f80ef17a244a469682191da503be92b8dcd012603bc248863b096e13647ab95230fd622dc7c988591eb903de0238dfb009a03d477d863b1c4a03dc09391731c4a03d477d80471bf6013407b81271a5a118c1068ee70caa1e4438fc2231e19195602380f509e204846968efb1bf603dc7128c611e92064c10c88ed1da606cc01e92b4824f10fc6308455093212546968f49003208340c98ee700ea1f8c8b784431e3a018c8ed92cb1e1a085c76940f5824e03d490c8d2c81eb389402381270caa3cf424a8dfb003203d47b287d91e5e118c38f865b0cc23d74a6f86fb129e2c3c1758b948e3f125431d87910d063c3438f95810fdb4aac7ae47d998c2197c3c88f0d0422087477393b71da519563c88f0d243234b45f786610ac708447734127808e37ec31d8e251e921fb46968563006212644488f2f1eba013432a88a524ae045c6e68089003e024c02b8e871e3a049c3ec48a59bf6158c797863b093222447ae8f3d08be47bc43488b9114a37340789501129e537c02c9246914b3d7489f8bff1eae537c45247ed9e92011c712801903261fb46fd863b11e61ca492b84911f262f8c6e68f5d1e5e119c95748f39bf601ac79e951708f2560c432c04300ea1f8c8b7918525563b9c8ea8f5c8fdb38947a481930032011c6fd804300d61fb4743806500c63cbc773846710ca545c954918490cb18ec92b84911f2637349578f5c8fdb38947a481930032011c035814903663d240348ed301d207661038ee681d337ec021806b0cc2019c5f78f2f1e3a545c233920c80d301ac7a48dfb16f6373407680e900d215cc78e866111e62fbc08d40e988fe4b32023ce2501d2002402e805500c2017c7438d2d1e5e3b9c0c280192b0a3b4c1068efb25264d443f68f492ae6119c0238865167103a60ec8ed301d23d243f6c495259910668318f0c81d331840ec8ed3225a3cbc9658ee7007a389456b8d2d0032064c23391c91df6337c5bd929326a23d5c6e6823f04b6094c02387e50fc61fb48b78b391e3a106479e80fb17e213147ae80a7053a024407481cd2825106624892cc808f2dec6e6804718c2084403a8f0d01d603ec62184191e7947260ec8ed315ae34b463092cb041a3b9a56bc49925990766ac28ee723e63bec0ec8f3d09220864696803119410766ac28ee703b247cc77d8ad7043247246964ad7a3e62b5c77d5587854e3d720ecd1f31df6076456bc4992b0d07668f995891e923bec33081d90c7608646968563020e2f443418f2f1b9a32fc22f824115ad562677d92192b0f0864696557baaf63c32ac2c2031df655fc1038d2cab0744b47975581832e06447a491d91c4955fe02a810b09dd2e260188b88aafb1e44786557b8f223d22abcc78b1ec13a4e26d92d69713016c2408088915308a46964625a4f63d743268f0d043e3b4c5fc8f570dda189424b848b093a3c7c7978f3d00030004a924625843e3b4c5fc8f5708aa49ec7ae868709262e245ec86571e7a373411f88ab098a22c431246879e9219c422a8f1f0d0e3cbc251864f022e55d4773927b1eba3a4c786821f1da62fe47ab8657115245bc29d91071c4a410c7434e939d2600b4abb4e939d2606acabbc53b1c491a1e22a84871e7a1a1c77395758412084c7698f0d084a1b2e29c8f608d0f016c314927b10a63d7413c86f70c9a0d8433a8dcd1152227445b853b0d96389434381ab1eae3c340d0821f1da555ce02e80611e3955c63b4831106ed2b363cb8acd0f3943d617290f4aadf18e431b87a6aadb0034004817ca9c700bc91b5477838202aca2b44e9a67213a20fac2e303e94d6e1f194e89bff05746ff51e9a3d23b1a9acc3fb076a0c3c18880ab26b107d61fd8233055607d41ed9477015607049ad547787b60fec119945722624d62872c5ed21c92e3e76b8b8ea6df0f449b7469b88ce51da312c6250d3544e623691388203176c0804cbf85e232fa91dc7c729c5481e1ce9206a08700b482145318bd614c27c5c4a124751a2e2308f8a804b0c8401244d789ae1a2a658c63d196130d63558c34a797121c91f4ccd87ce333218cc3cf063131fe88f8c7e99330f9c64c4c1d87f63072428c3cb10a132f60518cbca29f454c8a7532187c653ca8abc3f90565446e42983789be30af44004d41a2ae17da35fc3db0d7e4c8265fc0b5197d09f620183c684f709ec88d8df904fa37c269acd35040608646a0537d87c64f2c61346e585921b949be556ba1da3b9a877c74f21dd4ca62ec9328a88f0f943e59446aad314d497f48bf8a0622fa400cc9d019620029a1c39d26854e0e9c18602aacf1e243c08344aacb179c0e955638bb6457aab0c2bb08194eb62e993acaabf17643dc550d8b0e545264ec5db193937ae6f58f6a9f4f34d46a782071f4d51cea869472a657074c20080e29d7b173c9954d179d7a345c77182071d9555762a48f30aab7045c9af4c678a32319a910c75d06b13e362ef814f24413a3e78e8f251e92154473f4e8d9d1e3a347c6520782d6481aaacc59b2889555e286860a86b30c0c1ac55558d4255543e185b30b7a1eb41db8694aaab0ecc1de87ad2aa716dc34a5551929e553e27f84fd12bd55360518a02aa97274c27c89c69d53) (q (ReplayFast.packedGroup 6 0x38940da8045808a55e2029c0191e3e318494a8ed300b2006c71291db1e1a014c0d380698a763d22029c89d00d1011600c853f1e3d006e00d8547008a34b47c5802d24ea3d2478e819f22c101160428f3d00323c7c630806b003a11bc0298e87008a076476992c725160cf4786805f1ec2062ca8b862f00ea1f9442e84310982130c7ab81a11b99076610e80911e19014e8ed8f0d0cc2014c6424085803619840ec8d2d03de126c24280851e9107be0ec8d2d0cc207bc7a481fd1da64b1c66980e91e1907f610e957c83df0764696801b0a8e231c33080859e3a476c0428c8483b3006c2a38f8b093e49d47a48aed1e3903be3c68f608037006c048c0191e3e1e443c686cb1e91006e3308f0d003634b40778dfb01223cf4a8b805300323c7c2378043003a214c6428f2f1d0e062c90640918122006c6968f0d0cc208741118ed319a63bea077c01b1a5a3c3402994588123006c6968f0d01223cbc02988528123115400c8f1f003634b400e8f0d0cc210fc024809128b23214743818b01de545c90640ef893606e42b989ce8123006c69680859e1a014e630821d04463b4c77d803925264d44149832921bd006e02c802d226609e400d8aed0252410c22a848d002a03ac0698f2f012237ec02691fb0885006e02c913304f2198471983fb18c24a547698f8b1e9200b47868e87253e0ddc0c7830f002a024400d8455093e123479e8f2f00a2014c6fd91f300d3085c77d405380323c7c221886710d221ac42e87f7111200a406784fb0b19006e01680590cc238cc18780152266318494a8ed31f163d2400c8f1f1c06034c9ac847f087e11642b98b3703b62b6200ccc61003200ec00d8d2d00d23cbc0428f510c76476424c8bd11e924b247b080531dce198494a84e3282201640fe8e331da63cf4786808b15da53e4a93831d08be3c7459b4053803202147a891d91e92006c696849900d23cbc0f780530cb22bb47438f1d01de3becabf9205114a537c7e081ab08923c34437834d103d03be00c80851ea2080c76992c704163c32042c01b1a5a03bc2498f3d00d23cbc0428ed303b221b4457821b1df618ac22a864f08323b9c93d90891eb9106604290ec83b30214769801b1a5a03bc2498f3d092e3d2422a80691e5e193c00c91070d163a1c6fd90430216086c77d40858032021419e8f60810b03bc22a80691e5e193c00d8d2d092e3d240428e87220e21b445784931e7a189c93887111eae2f5477d40858c92006c69680ef08aa01a4797864f003200ec630812900ae067c897809103b23b9c04281e903d6464c075918906520f1c1b79115187a37ec13c93f683b30064109801f1e1901a600d8d2d090203ba00dc01908323d4400d8ed3258e3c34630803b00d23a1c95a856280d3006420c8f5123b23d2400d8ed3258e3c340cb806b18c205240dc82111dce4a2c02f806901d3088c77d401b88323d4400d8f2f0d9a076200dc01b003210647a891d91e9201ac2338219040e087477d8ee71e1a47cc33091db1bf62fbc7439517031a03a443244198832088496a8ed2883303bc00c843304423b4c991842281eb089c4698efa81df006401d87d3008f491421d401f8c924c8a00cc01f1ea2006478680ef043e011a077c0191e1a03d400f8f51092e22a2076c64f08323cba00cc0f501de3bec00f8f511c4a31843088ee70caa34b432b80191da600f432492b127724acc61781e91e5e017c0318dcd04a611a46fd8e87052e03b40c287ec8caf184477380f50caa34b400f82211ea119560188497035e48da308c01f1ea243b432a803d01de3bec66f8f570c9207a407a801f1ea20854696849723a606bc7e082f11e7a1c0c5ca4575844234b220cc6510c9a3b9c7ae806711a503d607a8d2d003e3d4420c842384523c3220cc01f1ea238947a480f51a5a0884769803d084603de29e8f6081eb3d2407a8ed308323cbc00f8f510c9e03dc31580ef1df6087c786857510da22bc33a82091dce49ec7ae86f70cae3cf45708f568aeb007c7a8864f006203bc77d91071d0e4a5c91a84930216110679e868b1bf5106607a8ed3003e3d442408209039b446477340f7806203bc77d801f1ea2115423284771e5e3cf402d8b3e81eb3d240778efb003e3d4407a846508ee3cbc80f8f3c81eb3d2407b80f51e5d03de0778efb17f23d5c3248c2f1b9a03dc01881e9047e007c7a881cd1e7a1c0c3278610839b007c7a8864f0c9203bc77d8c2f1b9a00c47128493022e32840448dfb00ae488c74340f7896e131489484931e7903be00f8f510aea3b4c07787d91e5e193c07b854708323d24232885909263cf438881cd0881106607785751da619248ba4127844a106207bc5751da6192407791750fb203bc2ba8ed30c9200f40938dfb003e21642498f3d1ea21c447978f4908ca193c07b8e8717da073643688af0c4e3d8421288a681ef07ac7a880f7246a1d3c3cc409b81c6073404d40f781ee229e1128f0c81ef020c45380f690b315d402347d981de15d407a8ed28cab115496640ef81de34b22bac01f04363d42093c01f1ea2049c10d8ed288ff446479741278c9200f406282b7003e3d4463080ef1a5a049c02c88ad25123cbc333804d1eba1be413f847f08aa489476688691b9a22e40d088591ead11fe8948f872622047c5708517250a2c62093c01f1ea203de1078ee681eb) (ReplayFast.packedGroup 6 0x6478f8059008a3b4c10d821f1df63c34343848b093a06bc7978f3d113a37340108c0b10b637ec8b78295244a54bc0288e86808b00047ab80431dce016401480411eba000c7a88c6117f20684321802f25323bec6e681eb251209a412c82250cda3c34797912706ba3b3461e82a31bf5010e0018f51042a08241078d2d1da62fe477d404180063d440208efb00863b9c10a82091a5a2fe4769404380823bec0018f5118c2014c034927b0aea3b4a020c0031ea23184113820f043608946968ee71da63c340178269053d00060018f5100323c7c0208efb044e083c10d82250e0a34b47738ed31e1a00046e68bf710c2561c6fd4001884a3d8401480191e3e3184133829f1eba0004797848b0089000601480191e3e000479e849d008900060018f510c9a00640008f1e808300a400c8f1f00063d440208ee7042a08241098d2d1da63c34343802f084a06bc245849d11263d847978f3d1bf61c0c6058dcd04ba46a429f83311c49010601480191e3e000c7a8862900a601040218ed3044234b4343805924f606bc44e849d1eba373479e86ed06c10106014805300323c7c0018f510c52318402088d31eba193437692b3006a373487f8f7c80a7000c7a88f0d0c4a22a2020c0031ea2006478f8c61001e002402f805900ce37ec6968f2f04523c34958804104ba094c6e68297010a3df2020d2b103ca07a419386170c3244840fd823d06b900a600c8f1f00063d443148c61005234b400e8227045208541108efb1e1a3b9c769804300a63cf40348f57012219d4455885d00823df425b8dcd006a097408a80bd2565024663080031ea2089c77d82291e1a085477382211da601a47ab87011ec901a6321825f19be079c0058009065e0c9c91891210c3a08f41ae81f880a7000c7a882211da6085477382271df6014c37b87031eba3d5c07a800919bd014e0348f2f00063d441138efb0086006478f801d0c520d84a928dcd1156014c42e88cf1ead01a60018f5104523c341138efb0086088476982151dce006478f862918c2019c60480f504ce3d74a848dcc80a7000c7a8822103423b4a021c00301da3d42014c0431e5e00a477380031ea2006478f80911da6086c10f8efb1e1a49ec5ff8f5d1b9a014c7a481af24863f04034405380523b9c0018f5101223b4c10f8f0d2822014a048c0431e5e00a4773805900063d4400c802f01223bec11281271e1a3d2421294111c4502467c3802f00063d4400c8f1f24f62ffc44f81171eba3734034cdfb1e7a1bdc605404f8436049c0178ed280870734014c0031ea2006478f80291da600bc1098f0d084a3d840218f2f00b6022c0d780458a723d22021c0191e3e00a476980031ea2083c77d8bf91eae010c6e68f7d10b645bc01782131e1a4a5c7438651220e3d248e99243022e1102021c0031ea2084c786820f1df6006478f95052aea3d22014c00304123d4200dc1a72a6d000e00c8f1f00063b9c0218d2d009e011476982031df6006c7128069035600a42b4808d1f82016c0888f3d1e5e37348c291cf004100a60018ee7008a3b4c1018efb008634b400d8e2500d206ac02780191e3e127c2468f3d1e5e46144338b9310ba3d5c0148021096e3734088925e80d301140348ed28037000c77380451da6006c1028f0c810b38c47ae4045810a3d2404880451c4902460218d2d010a3d249518e8709424bac02780031dce4b1c0d68f0d06f202341a689ab0726082c5a782ed1df5021604880851c49024600c853b1e3d021600c8f1f067a1b2a027c0431a5a006478f8455009e3d2422c921f1e5d013e22a80431a5a0214769802f009e3cbc02d865f08a2022a027c0031dce1e4478680431a5a021476992a31d0e0d3402792eb047e00bc31e845500323c7c22b86591e7a3e4c6508f5d29be07cc40e88b104163bec5bd8bf91b9a3d947ab84c70c5a1bbc8fa40858f2201a67868003040a3b9a029c0192aee3c7a021c05300863c340018ee700323c7c1038ed3258e55da029d57b0087000c2b1402580ba026c06f401b8f221e3407b8f48800700940018d2d00323c7c00d8e250cc2010c0488f0d043a3b4c669849b00d1010e77d80031a5a024438f4025800634b40298f0d004a03a2013c5a10375009600d8e2500323c7c0018d2d1e7a11bc04280531e1a08747698025004e47cc5bd8dfb1b9a010c04984c3014a01d2042cf3d1a5a03fca8b91f31df5014e00c8f1f0036389429f80ee804b000c696801b1c4a06440c28f0d23b63a1a001c0191e3e006c71280270cc2318494a80591da644cc13c80531b9a000c6fd8093004a3cf426180f1010a3bec93d8f5d023e029c1238f571742115424695011e5d047e26186330fe21fbc45a885f1db200847ab8455174102166fd8dcd1e7a006478f84c3056e09049ea811f0fde085c42f8f0d004246d42358f48804b006478f8027093e052c7ab84c7048e021477d93d5004a1fc479788b52796223c7ae408580323c7c93986390109009612380191e3e131c0138bf727aa11643f88f4910361e2c0128f608007014c6e680191e3e318494a8ed300b2198400d8e2523e60a9c77d8f5d00063cf424f91b302963cbc7ab886108b23d243c580858a7e3d82001c24100323c7c07e86ff00060762029c02b00a602120ecd2091e5d021600c8f1f00b2006c712853b1e921284831808b0036)))) (q (q (ReplayFast.packedGroup 6 0x3bea786c0df1da60cc445088571df72cfc5164ee78ba6505a76cc4fb14913b4e2e580df21de3b4c52484fb0bf2176c4f54ed381be3b4c8778a489da752349488a5881bf242406f8a369d9b0b1ca6440df81be13ec3b18a4881bf287c06f83cb13d6176c1f18c8f141e0a5c52b85cb2601037e50f85cb07964a4452c85d907ca037c98082c714ae0a5c5074ec1992628b2743d291169138c622d8f309c4b032c58345718ae215b40b491f0972b553c2818b949c0705040668e268fc313ec3f04dfb9e463cd422d84691e2600c46914deba14a1bb48544da79b4e37366e6845b292d373679384751a41369e7888f1708d2347a6b3c031007606ca69bd4990062099a3bdc77b015e0052698c95f1a5b13e44aa427d846609f218acd2d062a46ea696c61f0c4246ea667d4391933148c79f499b858e0b7c4cd4c818d1e027425a4b7d8a0613ec5be4c6187023502621d5272232481a605c3e5112a22841a7885708210cc61cb8330978316d494e46bd8d2a188a355c6bd0d56188a3bdcbc100291dde3bd87770c4530261f2953497ff140c27d8b9c97ef023401f4bf1a74244e4a5e904497df0f941f794289653462405049b3965226cc1c089a697db13fc27d8b908cff19ec33f862296530e241c78b28862b0c546524bdb8ece1aea5e0d18924d52ec62918ea8975f13fca114b938a5e1d0a5a7c7552a612cfe16c8bb0967305aca7c4b3787964cea551c16915452c9635a90f4861f0c3c9e44b178b9a2e7a587c4fb173d2bb627d89c695b3161c7a54ad7871e2b362c38d4080ab021c953805503a12aee27d8b78956707c41aa48078db6201a551c15f0029286e91d89d28fc3176c3f08c9c935703946fa492f86ba44c436a82ac82870044004814291e700b47e148eda2820672467c389071e2c9214bc3db0d6a0a5ca5448bf8db655549cb85b30ebe1dac3b288b511734ed48f34875a50e1cda264c5cd0b0a10a42fa8875099122d639b945e915b3cfc3938efc915702fc454c85b1b9d20ae94380c3105626c243bd2872a3e4f3c655876b28bd20ae3b28caa849f0f3428185cd01461a644548bcd0b5a132c43b88571056093a454c3cd112e22844118857049f093c1d687dc914f04dc0cc424f81461a64127473f8e7e48a2452c7cd1749227e1cb929e913b173452546bb8d765472449c66b0ef9222601881ba90df1e5ca81879c90db1e5c5668abb0f3921ae40d8da690d30e0c7604867874a4cd23ebc2e1290d18563eb861490cb176c5514861945e0e0c510428783e20a1c64c86c30eaa1efa40dc81b15452176129825b078d216e52580a313fd21660468d38903f102461d481d87122d92327c3d30c9d1fde8af8a2e816f10040df86b707ae08cc17286b128d6316c05b87f6820b01bc08246058b9e14342cd86049037032c58b4803861e32023fbc6d519365512144c2c707c208b41448bc08fe30b4c0fd417d993643840be47ed81ce4d947af4013880a17b488f91d1272e004c62547e589f62e6a3eccca527fe4ef418a47af95d2076c5a1471f8b0e1692369c0cb07da01b41618bae8d9b0b0c1678ab28d970c24497468b8b3e4d12343c5d101e119661fc9104882f0f941648417180106a62f383f707aa2f6c0d484188caf198c8f0887a8cab03946fe435187e21e7c0de90cd21920d44420465185c20e848c3464f85de4c7a326c3db0ec610d4a0e86450f5118ce33b93b48c5f1ab4a34462d85da4c9a315c76f07fe16ec31391b1226a1b5c36993b523ce188a313c31117e918962cc874910f61d3c1d193b50c231dc43cb458f999221ec1ec874f0b6a16cc35686a12a521cdc1dd87430f7a1b5c9da45758ee21d9c3114569a83247822b1c0d521a514e6369955482e717ac0b981d689cb50541d444e38eaa34f224dc6d72a1d125e2d094d881ab0354925448d85a6014a240c0d527490a7e1cb829e88231f2c208447fa802333c3d344518e6211263a386d48887144c2e786b3248a18242de8ca9286e1392220c0370dcd10c62a68bc88847173c9fc44198ba2181a203c4f127250d860a88850869b1d74000433186123382020c5cf00810cbe2e79112833b01b41c8819c86530f643a78cc2864f2c640658aa4854f522c6f542a38b4a200c9d8429f8612526a14bc23305ca4c52133ceff1e0e116c780425d80c2230a123c5d10f5d08f61e6946283fb1734a4641fb879a511a0f9c6b50e6107be1fc83d50ba6453a0f2c3a10281076632e8000839b044411c80a0835b06b46b382071ef106b610282111a6d049e7b5821d1f6d047e81c82051f3103de11982b481eb0eec87b40f18b3e4fe2077ca1b026e25c2076c3b50f461d0a074c20b042e34c206fc3cb288d02f62f380a58ba2147c304409b8bce02462e88608810b101ca094069a2be433c862405387964df2028c2051f99013e8208fbb04123dfa022c3ef117d010e2ad85c68083179c289860880530f546f740218ba61eba00cc7330d121cd2001c58f2201000600c8f1f00063d44000845508b611b423a8f2f1e7a34b40108efb2232407cab5402180063d4400c8f1f000211d4696845b1e5e016c2388f4908aa013a000c02900063d4400c80011eae01047ae80431a5a008437c86f71df63cf424e86868087010c77380031ea23184113822904423bec78680691da500860008f5700863b9c01480031ea2) (ReplayFast.packedGroup 6 0x2dca5dbc74f0e9221ec3c9877127692bf65c084f916f101a60348bb70f962bf450a8afd20721de415983dd0b9625a453c8587238605345034bb794122bf60349039146e1f2c57e8a5896c71f2c4ea4afd8ef227ac4ba85cb0b0e0f848e1814d14592b7e34087930e9a432a4cbc5870be91c7e16d8c2280d301a4507442d8b9a2832034c5cb146e25d40349039085a176c2fc86159142215c853442d87c22a9c2ec94e10bf2228442b90a529d22a944f0869d13b910ae216842b0c2901a638f8bb700d2265c3bc90ed15f901a65db871f21522d8c8678779138e2d7c2ed806905762b7a5b1cbb70e3e42a43bc897321c22d8c876c14d0b9633c2870c5db059201a45af4bb7a1521c7c2ed85cd0bf225d444a90cd176e1de4516471fa07229e4854903921c21c7ca878f3f0e423bf415d89dca1c342a481c90cf0e3f1de44c38aa515160b24862885510961c7a854c7792151433ea54928721971d1c7bc50a996f240e485489b70b9a17e444a90cd16a6457c54850a98bb62a42853c2c1184540e651b903925223df2852c3e1214940e65249291146e40e450785cd13fa29641e682bb288d429615d923ca07317349488a371e3e283c81c897514b217642fc88a110ae53a434e8a1ea073295c7ead4e114b13f164e994e113a93eee5038b3714093ede894827090e71474a4947fb935e0e044d145ada2861ee2265c5cd0ff61ffc439889b099616b42fa4fb592be24b436489609f5b2b3c15e82d71611322e3648b8097fb17345884ab5a88e258206fc2df17fa0b4c55a402581be4c2401246e98e6a1cc433b935119161ba2012c02501be0bbc989802501be357e6af83bd05de0f4c9b84173a6fe05ca7b3d3432195009606f9157004a1d8c7b34fab90a60d9c1b285729dc73b8c7634fa3806210f262ac5cd18a905ce8c8916502e53e1636494909017202c406887f11324d742fa4f678b9634c4496896129c2257a5e5d129179609ba771cfc51f5608247fd4c8b846e322a66dc5b3239504ce1e08133231125c62da85b30add253676f93e91e0505ce8c88cdb02e51cf611a80a0840308042b7457789f62cf2012c0df2612037c0128595250e15dc04782ef0e7a4f742f780df004a166439e88530b2a1d8c2bb808f05de2534295808d0c9a4a1c5f88971011a05040778e691c9e08a467f473d804a16543b180df0bde16641e98577011e0bbc4a6852b011a1cf43c587a904be06b24b8c87b0e9e1aa42ba87948e7b00942ca85990aee02347b34577804a16642ca85ef01be02343b183d3073630843c7873d0f2216d42d994a90f5214ac4a68ee312e2214c2bb81f892e325342f7852b011a3edc036807112e13b8e12f8f351a460884763402581be0094771808e9edf16145234ee3a50e009406f83d307421cf477194a30d6a52a42da85b3262a1d1c3c6856d046e188c332872c9dc7037c1e9873d004a3dbc3c687ab0f5216d42d98bc10d5215b49628ee30cfd3dbe06f83d30ec617bc2938bff004a4c7c66c9038854f0a9c7b98fad0412400a39ec7670e793cee55380cb16353b8e5c983bb08413b2e6ab8fd504223eb20b7c0510f39009606f915707a617bc17780250ec6039c072852717fe3b2c0b78ee30cf6547c79d8bdb8f522f6c3cb4f3b8b6e1d1c3d08c310cfd3b8e177915701ce05bc3b18527250e44f4341865f1e663ce47898f2308b23e5a765cbff22ae039c1cd83a519b23b7c79993d71e720a042c389988e7b1dc43c1873c80a3128c02884aa835b3b1c0d68d65040e3ed20d6c21d2711049e7dd81ad024d2f3e8d78bcf04263e125e7cecb040a3b8a028c031231d013e02780510426087c7b7473d8d761ea2028c0511f45009606f83f707a6009420f416fa50e1e6c92e87710aea1aeca8f82372aa5009606f8bcf07ee17ac0df82ef07a617bc1cd83a125b6074c0b78763250e079492680250a4e2ffc21e873d1e26386429f8f3aa14305046978e2700e203ba0cac18b19e505fe0bf8cf31a3a0654692509f8c36422630f8682a0c752947a390458a7e3c5280fd47b1e493ff680f8ffca0733cd476f820f1de1407e7e6909f0df2429a7e6c6f30e0a42827e1c9990196261a407c5db101e32724cac58513293eee0d68d46894b12ac252882108793ede6aa8d45041e362a7c3c5750f352c5628184fb16293dfe4a487cb12c1037e06f8a3691db04dc2c388ed0be926ae23e84711ad9037e06f89ab250e52a43a38f791efb1f2c52c4f79893614e43114f6b8b16470a41bc587026e17d41918837114126ae06f89ab1ecb25247aec7cd12bd26ae3b180df13562ffc2f785271eba3d865c087c717053d76948939b1be926ae06f87cb0f9a2eac06f87cd0bde149c5ff929127360c9c4d54e319c623d4a4a1c5ef187d037e06f869d0ec6250a7abce251bf9315627c94e09287250c2f78c5516fa30fa6fac0e51bea38967128a909da71d3c7694f5189463d2601884aa96730c243ba83fb072e2ce495d8ed386864ab48b04c258b6a30922bbc0630aed31567698c549e7b46e48b04c5598aa037c34e89438bde149c6988f3e9283250427989429e5f19a432e84aa999f17bc66740bb8daa0ac435a80ba9e3f0f941f08b1a9e1b0f7c1f08afe9df7140c9944ed3a1de037a62ac0df21de3b4c06f8f0d0d3a228442b8895219a17bc5ff89eb0a4e327462a8a0f21c2)) (q (ReplayFast.packedGroup 6 0x76c1c8824b075e20da142c28514ee1de25acd39b1ec12b7e3e587cd17551de6034939b0eeb3df451b428594ee01a465782850eea279466e85cd1142215c4f784f913ba0f3416a90c5288e278c3bc89f08eeb01a453b8caf050a201c658806914ee32bc14289e52a1a201c450885713e230244ee89e1079a10441c483d90e9e2ce44f142858bb62b7c51b828507c6176c44a88a1219a215c8af85fd29d205245ac8775132a53344fb47758eea38a494f4adf8bb6543440382eb0bb6225445090cd10ae457c51b85fd02923bf456f82cd13ed2b7e1f194e90eea38a4145929f15bd38a61bf8397277e0f344fa4cdda73632c45e68aa4995f32bc4f54373872e0dca657ccdd14ee01a49cd85db050a176c44a90cd22be32bc1f181cb018a07d45164caf8bb62254866915f16a622546578a3c99bb0a5c0344b5987c653a44fa94cd14492bee4fc82d114752bd61e689dc95bf28f49ad8a2695934b840344abd8bb6436253bd30b00d1265644a90cd22be2d9a3dac895219a457c5184319906a208c168831926cd0a165e68a5684070f9c0f8828482e717648a187b480d301a48ab817283bf2254866915f140d05ce0b98a0d02e6080c0ef8a150f8e2c620efc173142a05cc0ef896902e629dc2ec899494ef13ec4964995804a17340b989970d13226c3ff88fd181a27ca0efc06916b205cc34482f329a64be44b489950bb2173455e85f509e629dc57d80ef03be2bd255ec895219a281c66e89de82e7172c034915702e629624e3c02515dd263e27c8a56904b4be45b441758b2a3b5a0b9c2030f8e05d45ce806902ea271c5ac90a1104a263c1ea8025028209344b989e907ee05cc50e8a2b026e07c40ed8e28931f00944fd4825804a17644c78abd037a23bc4d689a1213a209255ec5d90b0e2b7a4c7c98f15922af486cc587295d42869798068938f05d410187c7149e05d403489c729a627a42c38b5905e64be42ec8adea13b1f544084faf9ed63dc627d890a9ed72894476890a9b5f23b4540494f89e63daa0bac2030f8e05d452b47b189e613ec4a741058b16535408246d391f613ec54e417580d22d644ba86d30f6205d45d8c4fb121105d60a080250bb201a42f78175153a2d744768a1e96bb23fc48083cf06060e1459ac1db106d2a7647d88ed13e926460ed8dae82eb05d48c8839b153a43642ca8bb08da71ec401286d3166a26425acc74f0e9221ec1d09313276a1c945ac46d38f6200942ec8b3511f613ec3694b3593d6040448446d391f61b4c4ee47b180d21ec417994d325f22d743448b3512e91a262ca868896b31dc43ca4b358b0e17647b884f301de2d6454c81df16693dc62ec90dd0be91f561f7879f0fa9080e1018a489daf1dd476b4f4987a60bb498f4ed78736536271dc025124937966e78d0581462772658c5d9154d2a763ba839b223648024e2ca3128ce25ea349c6930969080e03483d51e923b5c4e28579153a13cc27d8faf05e64c7c66c820316bb0f543a7887b0d3a40241d0820f87764842101c0ef028238ec7248203041e083471b8e711962341254ec069138a15e48708f491f8a26541f785cd16221d545ae8a9d1f5e02348504b5d8e9e0e843cb4a9d8b9a43847a48069138a3f142ec85f9112a433476b83d529a60bcc98f909c938b01a476b8f4921c217346f284f109e613ec4a783d529a60bcc98f8f71138a2a74a338b5c9ee30bcca6983d5262e2db499b87550d861ccc3988677276a1d243a3814101de2e4c73783bb1ee1379603490e11e923b5c8768025017e17bc6f250ed94b20f54179931f29a6169486ec895219a42764ba89eb19ba28b26f2c523121243fc6f249958b0e26527e2c5870b0a27124e1c5ef0b0e270a76bcf491dae3d242f785218a423cfa100c2010ad919e633c87329e9343840348f4909f616547e2868915b223c27e2cad92a953d2687080690b2a43747a480251f8a1a045db80bf2226380a7e2c5ef0a4e3f142c3909c9e931a247e283d514b24c642e68a0f29c243b2344c6810a3a0bcc43994dd0d5a471c34495191e9210f286ec06907aa437401280bf004a2424889d0ff1b9d441e87b8dcea20323f405189f2a1ff028c4fe50f7aa9a243286ec3f721b943d63648a588d271a4c1e34fc58b9a3f144cc50e1a2ae01a286ed0dd1e7d23d627c84fb11e94376210810f25b52aee55d89489e773cec4b04b758f962dd2208c3e508213f363e69440882f1f2420b46e58f921b927d6cfad01bf03ac06f4fab9f563362385c70b1f992e565ca95509a632ffc6984337866e4372865c57b2a7107961d281e49df71f1c77d50a987d642a2592c3db16490a5e34e82968ed3009452946278ed2189a666c40519991a26344954692670f8c49945af8b0216ba854c15124412cf6200954486e70f5c1b94b138bbe52ea53dc3e107ca0f8c53d4adf96be52bc59e406980d2292230ac6150bed01a603484f3148243d451b8b130f961f3456f8b9e962743d48658a371626271c54f83e10bb616548708b9d0d022edc59e85870b9642a2870d0e10ef22e7c1c986e4a1eb01a427c8a3721ea1f2c52c8adf8b2a1db456f8a56a1eb165456c8974a1db2a945b3858728cd433e3e58b0f961e2582865ca49252201a451b8f7d25223c7c2ca85cd09f225d452b8681176e29642ec8a1f0b0e42a61c783cb1a8140e65bc8c2389e6) (q (ReplayFast.packedGroup 6 0x21544258bcd14b52ad638f8a5a95670e4ca7b43238336287c2ec838f07ca17341e58acc85470f2c16681db25860ebc191419b9566066c15180bf120652dc4fc4ab383360a8c559890309f6250a14fc74f053d2ace034819b0546294c2c085ef120613ec1ed869d0d6a05047a58f3f0f52389c2d1849d0f1e34bc0c88f0e85470a8c52c4a8f82a2053c54749bd87162aca455c4fb0b9a227e4768a268b5f04dc2d742a383362ec445585cd0bb216042fb889521922f1c44f8909137a29dc15189f6937b242405f94b707aa17642e6839b0da60c24947489f956a227c27c8f70913f22ac2ec85810b9a17cc44a90c9178e227c56a8a2c913f22ac55a85d90b0217342f9889521922f1c56c889f11562ad448485cd137a538450749bd8bb216041e98a1328921d541cd88ed144a0c244de4ad996ce53845034ab585de0f4c7d2889e915701a4455489f8b9a01a445589c7156a02fc44f4ab580d222ac2e685d90b0217dc44a90c927762ad256ac39b21f522ae4ad8769115527162c093a292172a4ca6d8b548fdb0e5c3a78751255a304c0b892ba845727e41e78afb0455066e52c8a830fda242c51b83f70b02175c2e680690bee225444c90c9101a2f1c56a8b6715b20b9c06c81cf138a0524ab68c4101820464035819b158a0dfca634ad98b9a175c2fb8895219248ec5e38afe95ab160452b91df0b9a175c2fb8895219248ec5074a8380d2294a4e2c2e707ee08cc56247ed80d21fb452e8a3d150605ec4e28a8f15a7054474449c58b9a16044e24a8393e2173429791df14291fb6034890b0b9a2a0c3f685cd138e27aa3f6c06926161fb2564c1d1088e0462562c0d924b6073a556cbc71459242e034890b29a628da485c5cd15562ab45298581137617dc44a90c912162ad64e38bc713c52ab651e8a83947227944e3c3f12a7926f67698c1093770bcc97c49278f360ddc1ba86771909242e4e289f08cf3175c5d3452f87da54f2208c8730cf2006435693b50aea1d1c3c9424189fa1692034c069149108ae0ed824a80d301a4120841109f213ec115890b273614bc6f2894a921708ac208824100d2201c29790cf157508ae208822b0bd601a4a388ac91a6120de41b87cd0f8e26f241bc9db0f9626ea208c5ef048220dc208852f004a01a4293939b124e02fc6e280a319b91046034822b0bd651c40128837048217bc2939157017e229c2088a030f8e2802453c9610f8e242a41bc069100e20dc4ea8837159209043e589b6906f01a429788a7106e2d644038960906f090441b8b38914f20dc297802500d2201c577852f158a090241bc069106e201c52c4837914e14bc115806905d217342ec8837088a2d74657899692c71b0c3968aad0e61229e034852f004a201c577852f004a2b4c0344385870a229a208c0a31b890cc6450824f90ae2cfa120c97504824a441154241849e14bc5878241045614bc1278bf5079a0cc41e684fb0b9a25141c485871b350cc62e683e50bb213ec1988ad71271093e120852f15aa10444e3824f138e0f342e6896305aa2ad2127c2d3049e2eaa208cad5048214bc2e685d907ca17e4450885715062b641e687f10fba10441c4894695b32a0c12085cd0bb217e445088570a5e38ec59f802515952b562978ad5199e165456c4ad58a5e17bc79f8e030a461a042ca8bb6848314bc1208d3115a932be44d87ff18192b56120852f004a17bc05f8ad5195e028c9c74caf8a5e00944fc852f004a280c0348025045610042e685d925b21b4a56ac52f12110906297802500d22b5427d8bf515760ba422280bf07aa0504066824d1c9238dc1208db897eb13ec71d4ad5950614bc0128069017e2b545fa85d9220d2fd65fa94b712052fd62e685f911361ffc2228c0d16b92b560128a03004a2b3c569c5d90b9a11143694aad8d02148a541d3af045520de1cd931f076a3382297c22b0bd651c403444cb8c821914a3442858a5e2fd2115c97500d24e6c265822b13e220dc3e58a908457132c41b8285004a173403483f515924b645698ad509f6028c6578a8304562ab2657c5d90f8e36ba56ac91b0f8e2462569c5cd121e13ec65744cb80d24e6c2654ac7817e4e3a493c92715aa1f3457949278f961f1c56944cb850a132c4938837158e2d6627d80a3004a02fc6e2806d059e33ac5ac8fc1093a161c6e34b599a3646b46e04b398f9628da563c02514062b1601287cb13f1132e49384fb0bb620dc14280250b9a01a41fa8ac925b22b14563869909952b1e27d85db0b9a3daa265c0a309f630342c384ca958b2b143e388ed158d2b164768ac4924f20dc1428069124e2ce45ac8de58f961f344b14b39804a01a405f8cdd1bca1d243a783d910f64ed459c8771000238a436c8dcb0f662c3a714c87b0e924ed43b8800107b21d3c2ed85cd1b8a4b8c38c8bb71b9615e43d987b50be9379606681411b59337687b87cb1205249e2ed8285159234c41428025106e249c03483f525e6173496c8b5c924f24a43e38926906f20dc9cd806899630f943ee4caf94e629942ec88ec922f13ec48b4a9d87f6460241bc285004a02fc41b889f9bca23e241bc2850b9a176c41b8bb10bf120de2ed8285004a02fc0348895219a43248af8dcf21ee2f249468755029229dc44f883709f6380a53bc901014627da41bc5cd113e2a740518e028cf31b6433c4779879e) (ReplayFast.packedGroup 6 0x4ff441d41f382a217d44428ce2820b07cc0828a3707aa4dbc12694d3017e173424e85d70b5e43dc34484fb113d1a260a080cd1252264449e45af8bb216041ea85cd028209342d786d30d1213ec06688ff12020e2c0ed875d1c5638d43c48e2e8d1317642c085cd0bea32bc5ae45af828217642e692f907360adc17486d30b5e13ec06688ff03b60e4471545af8b9a176436985810bea226c34487ff045a30342c085cd0bea225c43f8823019a23fc2968779079e076c2a184c704911276a6980bf00d2256c27d885b00da4dbc0a089bd1b6a339c046849d0b0e36da082c1f300d22aac0828b8316fe16bc0bd89e50b02053c73f8a290eba00043c4838b1ced16be4f286cd0b021e7c2e681bd029e0fc47dc91c31022206443f85ae8d9b0f643a7887b072e0c2490845af8dae2862082c3d500d22aac2d786cd21ee02fc970931902f636ec54781048d9b01a455585af1376529c4f88a31157a289a2d7c3d500d216bc970931902f6041436692d90e9e0e84374c20f10f51b362e686e911f2278427d88ec820b02fc2e6895b09f6216c3668dbb1b8a0414543886310d516be03489bb294e16bc2c086e913c627840a890a90e2b20241c246e98b0217340de814f07e23ee48e188111026206443f87db0dd2285c3ae89d68dd31e7c36bc52d026e12e42d845af93da161c4dd8a21295e28ba18ac1db1b7907ce18a85cd00d21ad4a54869d0e8a07cc5c389b914721b5c2fa85af112d1b5e55d82f110e6308a2d7c5cd143221fc9e841f3a9521d1434e85cd00d214cc177864f03e61da404784f10bae16043c685f50b5e454444a88970d86432443f8af127a2285a2d7c5af09f624322d7c5af144d0c560348a530d6a173418a89e5147a16042e6814f07e2253c8e184f109f628cc340873505e2252218ac581052e2aac32781f309e217d444a90cd11020c5436b89f0862b3ee44f1875d02a2338a0f9c64f05de52a43a382970d3a4c942dc85b307b61ad40f98735198a4dc4374865b077a003418a46d7a2be50ac5d646158a4e34c479f44bd879a13e416a8d4c83373eb4a0f40ab833612f405585cd00d227f41e6861519ca030c3618a530bae16042fb88a110ae429466b852f16ce263c34c82d50e29185603480ab0b9a294c2eb85810bee2254866944f13d514be5da8ce5140d12f6034819b0156077c2e68a530bae16042fb88a110ae1c7c29785cd0b02175c2fb8895219a513c450885713de12f4672882b062e3eea297c5cd0c2912f6866944f13de10141ac8a2483bf14e499294a90b664a1c43a87470f7a1b5c31140ab8156077c51b41c79c4a071a0efc1df01d602fc88941df81d6066c27d85ef26ae30fa055c19b00d2077c0558b7f0b9a175c2c085f7112a22046728a2902a253bc4d840ab83be02ac0cd85cd00d228e42eb85810bee225486689e5184e0ca451443ad82a2053c48941df956a02ae05585cd00d2077c4ad80bf0bae16042fb8895112e21fc0a080cd185636e4614852d097a150a0efc0ab03be28dc0cd8069045717b4202911f23a22d6c0df83d529ce2f941508bea83bf02ac0cd85cd00d2077c2978a390bae16042fb889710462794a9e8a1913f228ec1d68699045514be2e68a39117e2a720efc0ab033601a4a568a530b9a16042eb85f71132203444b887f0a5e28440bd81df05ce2b144f189e102a20e12562c5cd0b02175c2fb814f28ce265475282d113ed077e0ef89de94230f5498f8cc305ce1d149e88a048a5f173429789ea937b04dc5104915912a43344f69563145d0a961f389bc815728441528ab50336173403480ab14a624fc2c09467122a06fc20285ed23a2447c620817d189502ae0cd80ab121710141acc3d70e9e21ec94386a92a5102ae0cd806902f60d64055890b15a62ecc54240ab85c6100c64d823307ae528499e80d328ee02ac9f394129217173448584f917090d660bd85cd16fe2b4c1ac4ab5a91e066a152ca11033601a455a82a486b32be42978a84854b17344818b7f06b21604119840305c628a4a3389e5037e036436782ab00c60a949e4435996fe17342eb85810bee28a444a8839153a05444d88755165a0d641f38a08956b4c24034819b158a16041e985cd159a2ad44d88141019a39bc3c088750d521ea2566cb7703352b165bb895a942328440348ac516fe240c2e685810bae17dc44a90cd03ea031406c81c713c92b1656a8a11833601a467285cd14222a747a48ab591f214bc47e4a9d93ca14bc5044a1192b63d245bf47f784722a723f6c401158918562eb85810c29066e0cd8a5886470c241fe81bf279208d41eb8ca50fd9066e0cd83230fee173427d87f113f91fde0cd832300d2294c2e684fb16ea1d7455a8a2c86470c8c0cd87f7142217342c08bbb1142215ca98875d07ca2b34a5c8aca959b0c242e685812a621d541ec83970e9e4ab41a092930f2928463fb819b00d217644e383e5297227fa4e3c855109654323fbc323033601a455a85cd0fee1604a98875d128a17342c095310eba2eec34e88a110ae0f9499b86c3138e284438f8a8d29da2c0a508c5cd0b0254c43ae8bbb0d3a2254864923b16cd1fde4ad869d0bb2173452d84f9179a50eca7088950d86284486682e326061fdc4f64ab58646066c034869d0b9a2ad42c08bbb1142215c853871f07260ea415b837314252ad634e85d9156a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5de0df8405018626c45ad817723a122d628e943c91570c0c0f88c2702ae4992452cd831b3e116c6b9489f9aca35a42368d608dab11ac36a4833876a3e6a150c00d001206020bbc2a102ed11ae23589ab103111ae235847708f235c23a5ce1b1c12063467947319b1641dc2328d7a8dab514c6c445b98016002462f407f8016324203cc07f00f20052084c75305c608cc35a8b2529524c943a585b70daa1a5439687312766198408482ae823b16e42df9153023909d6a0e827486b707c41ad40d5a7520c2c06a468982ae1d74344448186124eac0b18481072a034409c88328ebf1d7c33582ae906749b40d845398ba61acc3d38747196e0ecc92285390e6e3dd43114715a15205442bf8714905f1a8435693b50aea0a12228c2eb0ba61acc28b924508a21e9a374c3a107aa4b643a786e886330c6441747ed873a1fb236fc833233508ee20192450dbe37bc1da889f195608ec311489f8e8e451a36fc61d0dbe22d2422c6b91dcd210e11690a5104e4b0a365c39507fa1b2a41cccc90b6651c23afc5390ebe4e5c2d9814686af0c0c3cf8843108a1ecc41e83568f830e0441c43af85c608cc3e0435b8bc20fbc0ab875d15e20d6c46e83af263521de1f290d690eb0c0c1c08ca68fdb05ac2cc81b8885710ac2a1461187b618423e0d4f10fd91e8603b80148c2316643088bda8dbb100c36e476f8ae62f04a8c87ac870b0f6c0df8384804f020c0134139827204ec00a46dd90ee16cc9ca87c10dba21d21ffc3ff0ede44d41ce85bb0b661b7c36e86270c461d349fa87a68d7716d435486bb0f4221d43a1488b92ca055c4d741e183c2005241cd171109a20b441c8ccc910f25b43ae8976835317440d44885871a25aa151c13505451c7e38f844a90d721ac37e93c490d73be43878f4e83534c340d448638576014a423c6d71b9d20ae1c0896c84eb4b5413a4819a0ae426c2398d8a8e3f546c38f430f84660fec1874809811a46aa3dac4b524551de6a1a94332a911c7e3329119055d1b8e8138de1098640d2165c2cb1326266c47342cb85920b2c47546d791c6028c4b346898afa34ca32bc5910c1516be51a87cd149d14ce2d786d08a5f05440a78a88897304dc50e436181562922107c69d0d99041611c8014820721ec3a783d90d3a0e8410792d8815702ac081810515be1f341b0840513621d5425c85d70a5e33941ac8b6707120f7c0a88a0119c60f344438857059a1032297c5810bae26c43aa85cd19ca28945b38151111620fc425898f0be912e605580690206041445243618206041405587cd00d22e944c785cd162627ba0f9c7cb14c1041625c81030b9a01a4315858f117e14cc2eb858103be195c4d886d10eaa19f435681050bea13c439a8a1f145a0adc1b04105912a228441c88570d12041450281f3142d04161c78105169614ba344c9f5169627da32bc68913d514ce2c781410c5610244de88cf074e384a25cc0ab1efa040a0f9c389020b0f341f095608207040c0cc80ab00d2041427c87c703e50e164158405018626c48e886570dc60db465241f38b9a28f451c8ce51362175c2c08a290eaa07ca082c103020a28ea081c06902060664082822b03f2095606189b10cc617b41ea83f7037e33941ac88751056478411b8ca528d24f049ff41f98a6608aa081c069015604140cc810303f209263e38a5883f30f541fb85cd26de107c98c837f0c5e175c5128b671402263c1e783031669040e03480ab020a161c0cc83f7037e173429987690bae040c27c87c70bea226c3ff81f906460e84664874f10f640242d9825504be4f241a2812b027e55b40eb80c529ca24320fcc8ab1219040e29987690bae161c1fb81bf0b9a09243288323074233243a7887b201216cc12a825f056e4f241a2812b027e0024ab681f903ae03141c284fb0bea226c3ff8102870b24c44a3838b03e23a52124c5d70b9a3eba0ccc105049228dc2e6806903321b5c4f784f913da175c2c084b90bea278c44a88990a5a0544440880d0aaa0e143aa89e1296634f236bc0690332173436b8581029e1c7c27c91c307d212e4516471f8dae01a40cc898f0b02176c2e685f50972265236bc0690332296c27c84b90bb6173448a899689730f541ff8cc3226a16cc3a691e5270906661fc8be506fe12e44f689ef09f20d642c085cd0bae17d444c880d2776278c0a88199026e278225ccbe506fe0fe42e685db097216040a786d709f217d48e1889907d220344e293bb06b204dc50b46d7897217344c7814f0b02470c1f69309142512e65bb8768849301a405581050b0e2aac317824909f2298427c89ef037a053c7dc881110261f6c43f879f09f2173429689d7108e1d7425c8b67026a04dc14f8a248493173412485f5147a27c41ea93190f6909262e68249029e0fc48e1462f94ba1f1c52d42498f8e27ba0e3c3d1263104160e38105049228da2d7c74d0c5d0926a698012838f041445f80690dae092452985810bae173455d85f5112a433454881c71291092608286d700d2294c9ab92e10b1e1c7c2d784fb049224b22d7c5810bae17342d785f48e3f16042eb85cd0b5e245c2fa46d7820a52b451b46d382a2053c5424689945a2af450f424987da2eb4408882313fa287c0ed82b9045a0f3c12584c5049116be44a90cd141e500c4f5449d857247b2152c22d06060f3c0ed82a50572) (ReplayFast.packedGroup 6 0x33243a786bb0652172c35485b50b66552c26e8737061a1ef4a8c8f1d0bea225486689a90f9a274a4d4c983184e26a2489c8ad12f2035450781990c2222b44db89cb21de244c62a89729397261c1f08329139122b630890ef06c118460cc85d7141e184435b896f12f625e445689669393172c2bd888b04a126b64d6910d139918460cc854701aa332c194836102f6222c744897905931f344b7419981aa0b2430889c90ed20bb40cc839f011d066620489cb096e06644e749cb999626aa4e4c6e9059126e604782ed0dd1184616486111371271650d89d49377518403449b9999601a2308c39f0e9e184437449afa57e188a4d1c07d0f4126564ca8aa6933754840dc46a38cee1a8a4cac6c915490b2650782c91336268c5bf89af13720e8c3a7869d0b1e47ac4ff85cd057629744ca8a42937302ac4e749af9336268c5cd49ab86c227224d1c99b059218940344201a21608024cdc69f059126462c28a68927b4294536489d95ea4562164c2c9113a296c665806907461d3c3e281f383e628ea44ec7cd16fe332c03483a30f8e1f343a787c514790b264c88ba51322283c06a8ccb13da227451c82c913360e8c525893d09f21aeca708a5c927b227452589ff09f224f24cdc36112ed26464c88a56932f1614522498f931e293a4cac4f303f5264e193895e9323283c665806907461d3c3e285cb04823f524c6c98d05920aec538498d952a0afc53344ff8b0a13fc2fa494f87d2055c8e146bb8e9e33241ac887b250e16cc1dd86a90d761cdc3ca865b0f791f162cc87c4928f373c8808a0c927b0f346a64931a8c20d82494c3cd05aa172c8d3491f93e60b5450949158aa2000206ac0d5143d1f660df8c39046e1f62365c6cb168d242e2818b4691ef4934607488791ae485c6a446cb8f8e289a2cac5951f0d15a6281946c89033cbc3be40d581aa4dbc51b42cba476295a06aca1f01aa283a120c98f149105ce2ec8a5881ab0354485858f07b21d3c3d480c322d615a2071c58504810356071848115be296424082cb02e61b2c2ec90ef01aa23dc2e58a5711be212c52484f90be60c8e2bd8a5282e743bc191836100d225cc443897912ee173427c86c90af605ca240c69d05970b2c48a8adf0902296248bc3cd057647b247bd23b16ce2f1c52d448187b212044fe80d511ed24567be82cb122a1a7c5018a5105761d3c43d83a323d650bc52384f30852416c3938fe8922b0f64240862513fa23de1e688f68597102416587cb122a1adc41b491587b232dc1b085ea85970b2c52c491386c225ea165c2cb0bb2295c295841685971b3434f836100d2259c4b68977079a0b2a47bca53059628b211ac38716dd059611a926a81ab166406a813b01aa059403e81b291a70bec0cd8efc90ef140c52b481f8a0613ec4e5452b879a27f2216c84b0be90b2e160838710ed038e48480e30ed20b2c57b869d21de0c8c4858b15085a2c1429587cd140e1fc450a452b960a2c0c58f875d0f962c42165c2cb143e242c40f42cb943e0f843b4869d21de0c8c4858a61149e2ffc5b387cb0b9a1fc2071c0e308120b2c37582fb0336234c49687cd0a56247c852884d10aa4324425923b127a4a448658a528a571f3437585ef07b223ec852884d219248ec486916b1a5a14aa469c40905961bac0cd82fb01c6234c507452b8e9e0f641d1852a91a7287c28187cd0dd617bc1d183d90e9e207c295c0c322d621ec800920f18fa14aa40fc8d314b10b2e16589088fe31d7458842cb81c60b2c57b83a30e9e284c4f9858f0d3e47ac50a842d28121fc2165c0e30596287a2e4c57b0be9132642590ca85970b1c20483a30e9e0b2c3e58cc910f6174c34b80bf103e294c2eb84c90b1e0bec5008a4f01463702264ca6114a217248f584fb01461324523481f8c4a4a4453045c995e62b9c8f584fb21ee132456e42cb87b20b1c1f082cb0b1e4a446648a0114a645ac2e483cd0bae2ffc8ad42cb903e294c16588eb8b923322165c5d7058e0f844758a01079a0b2a475c5d70e9e0e8c16383e10d9a1a7c8f594390bf2456c44a83cd2192239e5018bc713ed207e3128a568ea30f5c1d181bf07fa0c24a558751194a304a165c57b22b1038e40f8999103e038c37582cb11ce23a487788ef11ea1734a70890b11ed239e165881f11ce10141ac89a291cf207c07188e70b46269a473c9d511a7011477d85c90d2e440a165c0e30dd6102440f82cb0f9a30ea456c3cd082d207e456892d01c60d843b182c90f9a1bac40f48ad915a1adc57b48ad86c21d8c1f080e30a061f3435b85a31d0e294c5cc88a110ae1f744fa45a38b960112071c0e313a6168c3e585eb0026269a2f5c58f12f5168e471896b0d3a1a7c43d898d15da22b2071c0e30b460d845a385d3072e0c243a790ef2571168e1fe85ef19ca0d84359869f0ba632dc3d383b5275e294c2c085a30f962d222d1cf4b0f1e1e043c585a306ee0dd4287915d00c6234c39540e381c6257c1b0869f0bd61f2c70140e381c62d1c35bcccb06c1038e071858b1409038e07187cb0b1617ae1b08539144d162e34f836081c70b1c1b0869f01c6228442b90c5214a1d8c55b40e386c21a7c2c590cb14a61da42f586b30ba6050465b8e27076603bc869911f0a1e038c92691992471162e2c5954089d3145c05a86b709d232fa46ec033005a0462467c3e31889)) (q (ReplayFast.packedGroup 6 0x4d4a1cfc36112e90dce47389fe815b1e5490787bc808b23ac18b80ad033215ec18b86e9008a0dcc05681990bae035450785f71142215c85289e4808b0c5c0568a0f06e60354022948f14ce0f840cc85d70b1e26342bd889c808b0dcc18b80ad033203545078a73008a299c86588a110ae24f2022c04506e60c5c056819901aa283c08488bd14e215ec7c2404586e60c5c05680d5073e0114539858f11a5011618b80ad141e0dcc06a839f14ce0f84531890f02120e8c0cc85d7008a29c43a791eb132222721cfc373062e02b406a890f073e523c539439f86e60c5c08483a3015a066406a8a0f008a29c42bd94490eaa0a7a1b9c8eb0dd20c5c0568a0f07da04241d181990a8e0e7c2c7829f0d9a1d542bd8d3306e6055c514439f93fa1ba418b80ad0332283c2bd83ed0bae09442fb81571142215c8528a3b14523e141948a3c870f140c5304359a14a209c48b433987da09440ab8944865713f45204291837606c42bc942681a722548668c2716a502b64fe80ad062e042406985cb06560a442bd862513d90a46056831702120a444f283a30b1e0a7c5a789f0865702b406985cb13de0cac4f283cd05aa0ce466589f113d213e4a23432b862e4b4c08441dd85aa0caa069c3d9062e04240ee80d307461d3c31286cd0b1e0a7c3d485cb0eaa1844350835906e7176c2fb9531112a2974a5a8a3081a70c5c08482910c4a1b342c78a3901a628a21acc5790f3a1d04908434f8db61d7ca2f429f87b21d3c3d585b50f521e54186863285230f6414841dd86720d3c18b8109053e0e8c1e685db04f2172c0a98a6116ce302c88695150bf2296c2bc899706b2263a0a9c5cb07c60f342ed82d50fba4c048d38d4d109a215c27c90cd219217f40e58a5926f61b1436386f10dee28b48648bc90f3e012c0de835102a61d6411780cf0fea12bc3e888a30b6210bc0ee85370c690a7e1d183d902760a7a1a7c33914ae172c18b8109069e431c51b434f862e04241d185db1212140c16b85f9112a43349698a3d12ae4a343aa814929f228a41a78eea86b31d243a783d9108a008435385750cfe1e6219cc403062e04242f783a30e9e332411d887b0b661f0c907879d0b422e3c290432b8bb20f9444e4291873e4cd213bc2d3234d07fe6828f7b14d5068e0ab893282c723140ff8661095504ee1848167027204160e187f6815b0c5c0848163039a0e8c0e7816102b651c42de94f1080203640df81a3037604ec09c8105047202b405082eb04ee045443687970ad612920d1c3170212058c0e683a3039e100406c81bf034634bc1ac878b0522532c7a941cd839e05840ad94710b7a53c406c840100fa328c0e68104852337f4075827906720cac5ec83c72436046408d8dcf05221e2c24180931ebe369c6028f3086b3389c7b1834517b214fc790433b86e6169213bc33b04ed05f681e8f9d043e081485995071f91058e18b810907b205f41848163072a059c6199197047207dc09c88ac82fb05f4665835886e750e43d8895486b31d3c18b810907460d646988abb23d63c3c76c838712810d663a7831702120e8c2f7894323d632621a0c5cb219614b491742c98e4e1ea20bec317021210049c041098b160b2435b844502fa1944084835882fb0b2418b858b088a0b8c1b982c9062e162c14b82c9062e162c22282e304661afc1a086b702fa1b743bc89a9103e12cc4b68157221a33c427c89da903f26a43bc89851312262c4c1898109f20f943f84445903e1adc16483170b164c2434e8359906e100c1ac434185920c5c984858a85930c5c2c582c9117e0d04164888b06c20c5c2c5844516c625ba490c3c9196d222e34f82c9862e162c976834119960d844e98361059112ce1b08069135a26aa1a0c17d19962a0c3a783d909660c241cb8c7b02fa332c54184b306121d3c1ec83970682190c43d44b386c201a40bd888b1d11034e8868a3c815b08e406984b3015a0282432c5d710c923be71982ae908f45b49748d18908b185c30c88448dc317ec3704839a2ee4fc21a3c2db05a224820bec3170b1605f414b8ccb062e162c0be8651108e10041ac834682fb0c5c2c5883902f90d1e1b0883682fb332c03483170b1626d406e80db108e0d844dc8347106e32b40be434788020f643a786cd0f5621ec2d986ad03a655b48b08c7903d20d1a0bec5ef13720c5c2c589b519960d84477806901ba211c41b852702f926e618b92f70b1526d618b858b080252cc86947798b9a25ca34dd4350ef250cc34d94748cf3176433c49a980d225da423c3170b1620e440f4131896a04c240fcccb062e162c40f829706c2211a40fcccb06c217bc40f8c3e92fb118c84048f5895612b44628bd9229914a62f78529172a3cfa478c78b068906560c38194908f02fc4238972820b041492848ef95da23c240fc8f5103e23ba0bec3170b1610040df91d11de205f405f8dc50dae2b944da49139c0e244c37986f92159244e85a8705215d22b620081bf23ba4ecc1a14753874226e22c5c58b10f61d3c1d083d125b2023c1dd9443255a337a308c61b0c2e1df22f5cfc311e1162e308858b0ea622b43e585ea915b1d4c2c586110332283c06a88ad07c21a7436689c8915b283c3a9858b0c22066406a90cb1142215c852869d12f91d4e4db858b8b16184630881990bae151c06a88ad122620dc3b1875310f6) (q (ReplayFast.packedGroup 6 0xd3e7bd85a11bcd0cee0b180d911f10ce60029461017e036402283ab11fe00141ea85cb067215ec002946107aa01141d2849728ca219c3aa87390e9a283c4548f7901961f845f98b408673502c4338a0e86570f54014924522961a9c33d8594864b0934192424ba8c2132c21a417d82fa1614520417d8496058c0be432583b63e720bec005074a0f5499a83250b3200141d283d5008a09349a1817c864b172c00283a507aa518499a832501b20d3c315833b11360cac3ff835112b60ce447e434f8b962aac2fb889b0ffe0cac0de835111fa0ae41a74351a816283465e8a0a869f0f3c4ad890d11fa241c29681db0f3e04a2195c89b0ffe279c4f48cbd11f10c9606c8045141e23fc4f087e114390c1e53b8a2a860b00141ea83a502c61ff2169d2fb242e06ea0bec17d1445092e0b185288303266c0dd4163800a0e9402283d52632106c1268f0f1daa081410e8cd480bf017c0b14129845a225444b88491046092c25f849c804f0e9401385a101064f8c0dc81290301054e0418681116a14742d0815285770f3c0ed82ba8397176416941538396054c53a42d387ca350215dc38306490a8e93587a102350a2e4ca8a78846306e4117c129028907ee2e687e083bb08ec61f41cb8d02168481b839d11e9001651b8005095e03142ed83e303964334426804513fa53ec50f40e391b2204444b80e30bed001651b81dd000a011425789091492287c4fe83cb05a654fa0eec1fb0a7207720fdca3713fa05cc0ee84af045e4c8442a884d1096432452c937b0d861acc16985cb09fe07ec52084f118d108be002890883bb28dc0028909095e27f443b82d3079a172c6a641cd83b6289a0d1c5cd13d1056686690c901c710c49464005946e12bc071800513f9054e1758852812b0e040d1400589fa001404a83cd0b960aec6a68a4903b60aec1ac84c51085025627e8095219a054a04ac4fd02a6283c2fe85db07c6072c27e83cd0dd603ac0c182eb039a432c04a81dd14b10256864804b037a1e7c3dc87b70ca60564420809506a20c1c3b04159845e08c43fc400593fa172c27e800502a72134a7d40058bb6054c2fb8585096e1bac07585f90a0e21e440290cb09fa0f341f18183219a17f40e5804b000a08b404a853914b102560de879f06a221041828158800b012c25b86eb01d6141c43c88b70fe60f340c18005019e0a2c04a83510c250a2e864937b08a214e450a4153839a13f2071c4af01c6172c0a983cb051627ec50084f9297d0a2e2e581530bb6073412085f882a701145128a1d097a27d2002c04b0a0e21e43f988050009038e4fe84af01c6054c14584fd0af60f2c1f1823b07c2104c529884d219a17f40a4876d2a1e4914159920b07661dba0a9c4fd095e176c1e58153141e295c20b8a5882a712bc0e685db0b9617e41f180e304f20d3c426884f219a432441188350bfa052452b832b02a62964041839d0f7206dc378838d05450d3e1f194b88517036425283d881c728dc071834f0516172c2bc8414851715e42e585db0bee228442b83e3051601144fa923d214a0adc0ee8a0e851715e4145434f881203642bc83ab13d20d3c2d290cb09e612ca1a7d4fd13b90776a5083b7069d038e2e5857901c6105420740e38b9615e406c81dd01c60f620eec57901b20772204ca370af2102425284af81b227aa071c0d913de12bc86580e3096727b42cb89e6895f03644ee88a110ae2cdc85289e307fe277a204c579095e102402289f51242172c16691a6895f03641d5c04514fd0a2e1f185db008a27d451385cb2a2a0f3460583ab1a82225414591a6894b172c20ac3e30bb60f2c1c68d4083bb27744f881dd13dd103e2bc840981b20f660228a2513ea24a44f0428b941e0adc1bf828b142d0dce87b8958847b43242078a58839f0e0c2ee40d981b24a440e740d98fd228dc52990cb1142215c06c8b371d82073a06cca532196228442b80d9039e01144fa94f307be324c50b40d9839e10142f680d912b6432c44a8881047a240c0e98149095d08f606c895b2196228442b823d01b2256c86588a110ae073c02288ff166e0ffc48041cf839e138a11ec8fb214a23f20e7c1cf1e3e03541e584090b9603640b98909286208f48ac84130af621345298a0f13fa481c4169191045a32e211ec409121250c40b983cb0b962c1411e858522b6104c2788a5910ee3b644268a4121921a04aaf86b3198d08f61e5840922b23504a1883811201073e2e5947f0646138c4fe8045143e51fc33c85f7039b228442b94fa82c328f45e38a2881b303647c784b282b72f1c20a8b3681b31fa406c815b275e294c86588a113fa215c50790a5146d056e06c837314a64e9c1d980d9008a1f7c25280d481b31fa40e7815b02c251fca7880d9039a172c02283d9047a287a1ecc679008a02cc08d811909e2145c15b83d90bf113f60228a1e8967324c25984e38fd228da259c0d5079627f45168a0f05761f021b9c045143e296455688e110ae27f41e78a37141e28b415d838122e108f652981730b9615ec11e82eb024213c42f9889521922ab452c423d82e6172c12085f3112a2284864885706e62ab45188a3d14c20e041ef823c895f138c4eb44a583b627f2217c1db13e5103e1658a0e87c30b0448f43d9946e225445090c910ae0dcc1e683d907ca103c556886087b329845188a2707be) (ReplayFast.packedGroup 6 0x1a42e987ab0f1a30843b1824d07360b9c5078fab1a2e045c14281f11645047e11b81ed01da009c99383a50b320bb417381991ece283c1698ac3179e09040418117021649144a6828527ae22442f88281023d057e0f68069046e073415385f11dc614444e187c71f8902ce07683d503da02cc03485d30f561d8c922930b02be023c3c6878f1f56211a152c1bf25b614c414793e082bf03b4979930b07aa07b405980690ba61eac18b8763248a079c014815f083e0cac1fb81690f160a8e8d58c3d179d05a63b88cd90f362b0c32f8573237246fa0afc0ed26160f540f680b300d2174c3d583170ec649140f3878d0f1e3eac68b8117050a31d42f88ec904123d02059c0ed07aa0c5c0f69327074a2fec2cc92ef26160bb41de82d319b20a9401487710f36197c8a2815f02d202cc561807d022e042c15142a581da07b4993930b07aa4bbc2cc8cd9074a0bb418b82d3046e0902142cedf0be23b82120cac30106045c5c7894c846f03b40f688bd137507b60e680270c5e03b4013946106c222f44e741cd81da009c8ab8a5281db28dc25e8285046e28dc3e58451039a03b403486251691073611b829708a228dc3e582eb050a03b4034859904820c5c5288a03039a291c7b782cd085207b2120c2eb0a3a1a0420841ed9ee607b47f04237846e1f2c1428a58846f009c0cc8b2d004e066411b80ed00d213a49d692df028225bc24e81371c1d08de1428f7d01da1664013819904820bc4a5486b5264a4a1c43987470b6a16cc19d82370c4615d433b85710e5909060138199165a28244fc828501da4d0c2cc824119b228a41e7822d057207c41c18c4906ae28f2076c027050a03b43e58a5c850b009c52981f989360acc1dd83b3050a20bc9ed8f7881db2dfc013c027261612fa069c5cb0bae279406985c881a316ec076402783f2009c1e680d10d9612fc1ea9319004e12fc0fc84c50f8e0f544bd8a1514620d840a887632296280c34b82a4898b12fc1ea931903f2009c0688a6116ce1c544bc41f983f24bcc25f41f983f2009c1eec3cd143d07e601381f907ba281c4ef8abd12d10f7625f8027079a05040fc8be507ba151c0bd89e312da053c09b8e0887bb12fc1ea80270a8e05ec1ee858106c205442e98c211cfd0f76257896483f312fc013854703f1009e25f93870996009c3e384bf07ba1d4c51343dd897e4c9c17683a50996009c18b83d5049a1f1c18b81cd10d228c2013c4bf270e132c25f80d10a8e131406a8bfb0ea60f740138b4d15022c9c3448b3a898b0c5c3f484c48997254c25f44c5942628945b384af13dd12fe51b80d1097b1f3452b44b7876a3eca117c2a1045d12be1c184ae81a3034445e84b3a8c20e7a257c3ed115510be2179403081b076c4ee40d181a21dd20bec5cb09e610a42fa889710fe150c2a083211d8e4b5478940d181a214e41cf4153876e31aa068c58f117e077c29c862b01a2054c4fe8a0f145a218c50f41538b96151c13584a509e240e4340808325024b540a940d1946e27ac2e5862b03be22fc2c785d70da226c40bb8a9b16b64744356867d0eaa0f24068814902fa01f42bd8f0d095e213444a85f509e21cd415b90e3081912be44089d6894b175c06985f4893b27e40ed8a1880c3018408c449782ba37b20e6c1cd1405123e6048a3688ff14e420d446b82ea26da218c17512e9106e0ba839e882f05d44c3441599162e0a1c2c297000909ae2bd8b7e84832fbc58583e716ad08f66458b0682fb328c135417582ea22f451b800502ea05f464682f1141e0b0477e417d82ea22f400282f10d6a21cc0b980050d6a0f6c3d487470f5a16cc2da864d250e1d8c2e5869d052e0cec11b86230cee1cd439684f10d86198c524817d047a0fbc3dc88df109617cc2bc8571064508f651e8a4708520b047f4417d941228540be8f1f0b5905d6002862d146e295c0ba823d0482173420a4241800a0f2c3b18241297d08f611e89eb070a001211ec41502e627ac11e8bcc882b0804524417594ae287c20a8175141e315400283af14b105d60ba84150b9a13e42ed8bcd1142215c002940d018a07d4a7a8a2c882b001452490ef143d05d6002817513d50ebe1d186ba839f0c0c0e7423d800a0ebc11e889482770e5409d43418af60d02209c5cb09fd103e3e38f8484eb4b5c13a438583be0e12115c7e9045510260c1893087b315e4235411d87720472187c1c1061d0a163b38284879b0c5c2c54109862e04220ccc317033105960578164815712dc055436183060d821d5c0eb1be90d661fd892e86a3172c476434f8b96202a19dc3db26e10ce6247847e864b123c21d43058f9a4c02100c763000905f62c28a0a82eb0ebc06a4163874a06e206cca5103f62852002c0d9095e058c182800528c20f5443388fb0b9627ec3f089f281b30c140be816301b205d4100857b000a0e9424b94650eaa1ce43a6800507aa219ca3080bf1b9e028c42d8a0d1ef2032c5f98a5084030014a3080bf0b96502c970894682eb058c0be8305064a15e42bd895b000a0f5402283a5092e5194340886702ea1ce43b893b5270a16d42d98201049a013a192c339000a0f5402285a1064903660b1817d060a0cec06c800528c202fc1a7857b0af20014a3080bf01b23dec1ea83a5092e519434088671bc21ce46f488a902ea1dc49da93850b6a16cc10082131ba9)))) (q (q (ReplayFast.packedGroup 6 0x2d6c14e85271bb1037e05580511431014e0298f7d015628da069c0ab04a9014e2c780510196014c53f40cb8156032c06980df0f9a07ca06fc0cb01a602ac7b040d38196009c06980df047634c206fc0cb01a6047c09481c50156037a094c503015601445be8ccb1661047e06980cb004e040c6658d3081a7032c05580270bde047c09480d3088a057c3e683af02d302fc153938e82bf034c01384450746071405583290e9e1f140af40d380a2032c06987cd168d034e06580ab00a204a408f81c504d62cac36e8ab90146034a094c0cb01560a1208fcccb01960714055823b0206037c135410381560144013893b0f9a24d2069c0270bde032c11f8ac6819702ac01380cb01a6040c08f844507461a7c3a791eb175e1f2c5f640d38196009c0948445041e18941d18a53053e1d5405580d30f9615ec0cc8a3081a7071406941298196047e055805116921f2c5964103819602ac08f40cb8b1e032c02888bf0a7207e4507857703da294a065c58f025102ae05580cb0203092452b40cba91e014450f40ab820651841b0805112d602ac02887e914fd02ae08180cb28c20d840288101015601a44d389a1134a0fc427d85cd0af6203c8e18a0f02ae0ba497c899c8203357c094805107aa219c507946102022afa055c051004e23a405589368253014401389388197163c02980510252032c9ab8a64819704a41ea816900a2077c45f91570c56484c5078ac1056e032a094d46102d2014402988bf141e29fc080c1011439032e64e80cb102a204c418883d1596055c143405380a22ed406a405180a21f1c3e6812900a62e0a028c1ff0f96014402981291ec107fe0288053175504a609483d500a207fc1418361026e1d8c2e987ab0b0e1d140ce834f0a0628020ffc31703fe05041ea8283026e08da141c1ff00a2014c4bc87c712f508de18b823f03b6093470741ffa5a604a40288053004e1fa42e581ff17fe08dc3e38a1313de293c40781010af61da450042378b9628544f88a51101e04042bd8769140507fe02887e9074a04a41ea87632296491435381ff0f8e284c4f78c9d102a20c450080cb07de0f3c15e822d07620c041818b6705060fcc60991f883ff014402985cb0fd20e940948a61142a27c4281880f1ede15ec195862e8253009c02988a700a3014409441cd873a306a028d2e100a106b653a854d1a123a4410a8e8a80a30144094cb3900a62962028c3171abe0144a308027017e0f5418b824d141a440418a8ab080a30f54a308361062e0144177833b077a10741d2897480a30f5418b824d00a651841b08169004e172c05f805100d2259c4bd897312ee0f3c15e80a303b61e7c2ec84fb0af604a2028c02728c202fc1ea8317049a05a43f483a525e601440ff840d13c60e0c6e84051a5e60e94a30816900a63274065881100a2073408089f7058607c41c18c9480a305a464e88110bb64bcc1d283d5062e0934a308053056e01447b381cd09f620a403594b1035907360de8a5113f61f54515412997ba14b409485f480a3014c02884fb03da0732028cc9d219a225440987db14a227ec5259455046e104c29681ed0f6628fc2a984f10d0251942d0843f00a102e605c911685470e74609879a82d3009c484411f804e3dfa029c16900a6009c2f7811f0dba08ec05f8d310a4e0a1415187cd1b8a0a9e45d85ae850b009c7b2411f804e0acc06186c313621d5467284050bda06fc15382a30f9a014c18b8c390d220a1408f8b1885670a9c151816900a6037e3e680270bde039419380df0ec634c49e140df8f9a0c9c01380e505f6037c6f942a7804e014c7ae82a382d228da142c3db2792236c9ff426b804e17bc5c0850301ca38941d585270ec60bec0cd8df284ab009c4a4422b8a9200020b4c16900a6009c12a816922ae08aa11bcc9d01960fb436f419987d2055c2d391c282d306648ab8053004e05a41e9876924260b843b18d31277627ac2e582370646203a0b4c053004e17bc1ea921302d20be411d8361017e34c42938dc50dae25ca0b4c5ef004e0f541fc811d0332455c0298317074a09aca9d83ff0476172c05f8d310a4e0934763828503fe216c0b48306850b377418d831d1b6a378c3a68747065a31c211bc5cb046d066614283d3004e455c90982e111f24eec0cc428980ae05e2142c02700a60c5c2f7826b07aa08ec6988527049a3b1c0ed88fa84d7009c029824187aa0be4909405380a614cc029802707aa51843159157117e077c90982b713d621940cc824110b61f9440d880129860fa458042418b963b640f6823782d2281a0f6c5cb0af6203a0ccc19912b5073642d8df113fd066649684af128905a62bd894e80a7014c51b415f94a6172c548826b0949014e01389090c56077c45f80531362030c3aa86c3141e047e51682c7070221440a486cf018a0a244fe405383f2294c31581df117e014c53c8aff091a2ac2029c1f914a614e431581df058e014c5458acb02022d7a029c5d70702014c08f85cb153e215427d857b0859047e1e5926681db3f1c7de84751a8d02ce2d08522804f03b40af808f02be03b40f6811f00d202cc01382ed05ce066406a83d50052174c195824d0f5605a43c592f3054505a617392f302d1057e07681ed023e01a41d083d50ec6174c12687ab18421e340e6815f26163eaa0e6c0b301da0e841ea81ed023e) (ReplayFast.packedGroup 6 0x172c1e5802703960e3c4424101a5e628da06fd3fb27a1014e00985cb01be0f2c0298101033226cc009802714620f7c0b98d4082030f2c2e580270bae04141ef8c6080a7037c1e585cb00a61da452993af0026009c4868a0304ee27c2029c0df0b96004c01385d700a617dc450885702022acc4bd410180a6037c0658027000a0f6c65b801314c20e347e640e380260e1c48640df8196037c0cc8013004e28f4a30890d14c215a4009890d12f6298409d85030b560d4206fc013147a04a408f40cb8b96009c06f80cb07960e340e540cb81960d840cc89a88197172c01380df0bb217dc44a90c906c22f1c0718a2912da0f5401283f5004e032c00240e386c228dc4ba8027004a0e6400240df8b96009c1b08025023a00140cc85d70bee228442b80df01c62cdc0828297020104160098a308203004c1b0811d01c617bc5878527020204141b0811d0332175c0098a510a5a05f2082c013148d04061ce85a1071a40ba06fc361023a004c06f87e913e1037e0138361023a001401282e10b9606642eb85f7112a43340098c2710490356200817103ee43e4401837c815b30841bc4029804e213442a8159280d009600980ad0202102407383610ba60f5401283f701aa0c5c0138029270a1eac06f861f25e6441420f81691ebd02b6080802501aa02b40e28c09004e17644e34101820204144cc8199804e00140ba8768820b06640808105133107160808b068333009c21881dd033202b400281c50ec602b408085cb14121ad41f2802501aa0f2c2eb80270bde15ec8ac9337056e258a056c1010159037e1b0802501be03520eec10112d107160e281010b96009406a8a09009f17641f2804e838b040450941998202009c21888fc820304040cc84090156009c08085d92a1a225486482ca833302ac080802501aa009c2ec950d02ef228442b848e820304044ba41698f0630841529364820300943f4816912ea28dc0138005004a03540808855109603ac0af876882d325d4013816782ea24220afc027219504ee1ea801306c2174c09b85cb030621fca1693fb0a8904a61b080df8ba60f549fd813701bd047e069897a823b004c4bd41058fd20092081c013162d038e0098a3c804b04144ef811d02060414013802502ea0f342e583ef0bb227842c38069081e279407189ee823b00940828027082d040e0818105941e009c0128175079a0414013817512ea0fb42ed8027083651842e58a1f00d228da082c0ab004a03742e5810514ad01a61e58068820b161c20740e388122592012c02513d5036601389e913c613ec3f840958bb6009c0714069804e2b5a012c069004a518404a8cb70792283c01385db191e28da04ac025004e1d8c02280051c0500961cf85cb0bb606f40348027000a1da41ed86b5012a009406c879f0f521d147ac8a0d0af614b425d834081b3004c01380d8804b009c2e5802503f65154a05409591fa009c00287690b960094029857b07da009c9e6825116da4cdc7a585510502168479888c71dd101a60348aa500d2025408185a3141d040e00989f082030f2c76640958026514403489191222009c48d8c0111be212c04a8769000a5434472409580d2004ca2889191222009c04a891a80d301a450740d3804e0802056c013163501a60348027193a205c46f90cd112a176c056950d00262712056c027000a432c3b440ab80262962034c92d00a602ac4af876900261b240738925057e01a2055c05312be009c2ed80959802132446f406985f23be2029c01312c1013e1e583048027009c027801280a30f5c1ca810502760c24739816703c1013e02283af0211004e50f801306c214e400983610476004c0278095004e0d843b183e105ee3bf2009c051004e014c034847f0025014e069805300a102560278a3680a70c5c013800502ea101467283db0dba26c43b280ac80a3009c028847f00d10146034805101a6014c4038c8d26c2294c04a80aa81a7009c0ef800480d3009c2188068812b175c1e58027012a25b2034c04f004e034c3b1823b11a50146027802708d6013c034802700a2323400289b680d3013c013846b00d2013c01385ef04762bf40ee40df8b96009c865852d0af648b2069c5ef01a501a6027806880a30394028406981ca009c028cf57129100960138069004a0012027c051009e0b9c32c40cb85c21082028c051004e17bc30a823b009f009c02780cb02ea0f72065c05101960d843b18240819701442f7804f01aa032c069c0270c29013e1fc811d07aa0c5c069802701be0d841ea914b0d721a9c2e98ddb03de17a43b1831714a616043a3873721961efc12688950c1e1abc866842f1f3a308402740df81ba032c013895312e625944b481fb11c50376013843081a726c45f2865923a22d6c0bb836d0f064f2414794688197009c3b1800500a502b62f687d880a7009c02940ab804e00144c340538bd61952028c4b3004e4d5c002402780a604040288027199621ec664874f021216cc1d783a3015a1d9405580d501862d6c9078cab01ba036c3ce86430272559a055c0d30f9a014c06589ee804f034c3e68053019602ac02880270bde040c54080d504761b74485816881a702ac06f80d30dba2b3a069c0d300a602ac02880d504d5037e0698053019602ac02880270bde08fc09480df199602fc51d85af13ca0b5c05180d50186)) (q (ReplayFast.packedGroup 6 0x6140c98e7e818f34940c48d06816b08640129445016a0bc41768b81016a031c17880ca816b02d401242278bc615b42da930c83df44949628011001206e40d983a3028907b63228246838b17446a1930d019102d605a80c787b6031a08dc47108e6367a063c5d10f564cb43a780c6816b0b8c0f68219038a02d408d82ed0ce62de417182ed160e0b8c0f68219038a02d408d82f105da10a45ef841501ce3c6c89e8f4e8237071410c81ed05e20b8c17682b715322dcc1f18bdf1f2e2e5c3e485e10f7232cc470814910ae139205ac515016a3af40f7811b00fe4d2a10cc59f0049083628a80b52a86046c03f81f284032fc4100846f08ae35fa100cd7108c641220ffd0c1217e1c0c85541fd847a105458541fb8c160092010d34b086e1b9c01041f98b6e36a20f9c5cf2a2632a42de934c83df173c983912283db556c012408582ba02120f0c07700fa044c0868b291345077e09b8b4683bb178c2c98418839722940e5846908ba41aa0e5d08d08ea41320e2c6870049068e3648b68833b06748618d56833b51e423984671fb906669e981991fda11f47f7419988ce11a48014181a60a283a0bec59f0f3905d62bf817482ef26c43b280c30cc622e43684107820e06020bac38f026e3e320b9ceb72062061c73441719ce23aec0c3904082d353fc68381911c11059e88e86e082b7053c0a88a8c821330545dc8185185903fe31d86410e6901d63858ffd0dfe1c4485d4049893e1f9a00bc2071dca01d47a28017009212547aa8f1b01fe04163838f5e81f312648b940178f163d6c00b81051a51005e07c91f300923d54330806b0f223c2c10e8ecf16f644ec6698dcb1f2a1bac79c801701fe4b3478d40ff88de056a07ccef901f203fc7a781091a52088c3c88f0a821303fc7a780f90f163d6c082cf8b2432388429f8f1a81ff03e477c8227043608946948ecf1e1606bca7140f99df23d1407c8f4f044e086c1128d291d9e3c2c21280fe81f33d1477c8c5d01f234a494a8ecf042e3c2c3c680ffa8223d6c29e8e2081f33d1477c806b0432088c07f8ecf1e163c6c31e93230a763882024cc5d00922e843c88ef91e16085c1118ecf252a34a2024c455091212847958d2901f2012477c40f9894234a424a8f1b0f221e2c7858f5b043a3b3c29f8bd71c4101d60cb818d1e16476c7414049809208347724049809208641118ecf1e16068496391db1b963884741801701f206149f5807500021f8c1b38c6d0fe609e49208df881ff3be431d8d291e8a198434180ff24ae052c6e58f5501f20914082846722323caa082c1092666145c7db81048213248c08482710a2644a207fcef91a523d1479c847901fe059c305810882cf34a477c812326220864767416198a20894105821704463c5c76d8ec3252a347a0afcf410a963c9a002c00522f5056e002850a82b300142c64155800a2cba09dc005138104d60028ae28253001452f411f800a293208ec00513a104260028950820b001456d40db81b605c2081ce57020339a422d8e5e81f70e4c1c5893e81c70b14160894a81bf03ac18340dd8ba2547a06cc40325c9034e7eb8fcf08b63f42065c0051751032601280c78b3e2f7c2cf9391016e182c28a851b14b2295c5298a490f921a6452084290afa419ca0e90b6818b4bc4226927727c902ee0899374816f1a1c52989eb2722287c52b8a590b3e182c27885d10f9221d405b89fd0f92167c305851b05c6193438f8a2d148207d40868ad0816f177c4fe83db0f5a1a5c2d48a0e8157173c27340958d664eb466d8441195101a636a83d900d22064237905c80d311ec82a40539a9e3f4c07d8dd6808b47ac2914029800a2d12013c00515d500960028a5480272574002c027004a0014022810907ae08cc0ba8029037e100462d80130d620b9405b80ba8027014c0098027000a04240cc8069012a2f1c12788e0812b00140138045021200a43a88a2c80d3001401381670211014e0098005004e0114084802502ea00a43a881990fae28a451d890321de0fac3ae850317fa28d2009c005004e0114084802502ea00a43a881990bae1f5c009890d147a28c407190ef02060cc42fc40298052009c002869d008900a60298005021206640138175008a00943eb802913ca23e402790ef07ca068c06c4029804e001402290ef004a001401380450212014c0cc910d00d20fc40ba80ab145624045b385cd03fa13e416f8957012a2254014943b281a0ea43ad875710fe43340ac86c30d8a031406480c706fe4a340a481550a9e032c09a842a8197009c002804502121d3c64b8175004a527414881b501ea01644df40ab800a04240138045009e0092034c7d7009e28a2029c005021206642eb8027008a009400989f1009e28c461390cd112a1a748778a61179a2942027c30f00a1001650f8005009e06642c38974809f15ec002c0050156009498585cb01ba009c2ec81770bed0016065802700a60014027819900d20f2c06985cb0395034e1c7882a80d3172c0658053000a013c0cc87690ba601a402985d9004e17dc44c880d026e067448440698bb2009c2fb8897106a25b44b7896707aa1eac3a282ba809f034c013815b07ca176401289010b9601a4027896d070a2d9a069c5d30026009c0af8895112e4324069887f02c22f1c4b683d50b96037a002c053019604043b18027000a) (q (ReplayFast.packedGroup 6 0x130470a417596e22ccc54b81751719006601487470e9a1e3c9a08d43003245f44434181a36e09da014c71d04a61d3401285130a3e4d0428c8dbf086a064c01485910b3e49640468da680531c6401285130a3e4d0428c8dbf03261744129874d086a2f4c126871d0e42060448e802883034c3492c4029805252040c0425b811a012a129c719048909363a68448848b4a0c01242418cee1dcc36c81f70cdd072e2a58f2c826f1d34941407583963ff403a870d0e0e4032014c43f030211642328fe2804f009c0518dbc804f00a40ed8026820b146c082405da3a201745ad413584ce34dc37340a381d6028a083c09f078d028e87f80a3026902ae09b802881231e2c395404b820e25d200ec01d0122012c0558d7c82030404a68423b847608f611e846d08c23ab211dc7af046f053c0a88a8a845308dc2978b60844305ec0778a871c11085637d87130e0e1c3477c8ef721b63bd2083c14102fd04162ce81050106041c09041ff8ba2009208fcb93062605e2051c0130146047a0c9c1ff147d06360c68193031233a20c6cdab031a339a106c137143105ce0b98e551cc611c473041ffa1fe24120b9c1731cda116472d417388ca05ca0f9c435283a54420e5c1ff1bd61bc437b90bc832f063423e81931c190606801947d1fd905ce22d8e58824b04940b990a308ae41b20b9c46108b64162092d07d20a211b4848411ba11e41ec236904e822b4074814845d1ac904060b981011cae061c757410188b611b408081871d65042e9b58bf6820b020c28d812281873aec6d281851ce102d634784ea815702442308d92814f3b1ca268c571a89024600e804b08ee117c6bf404b88f611e44be402380ca0df43bb930e803b1cc483b847d08ce41e200bc025002e1b0c00e80c3003a005c1788a5721ea060200ec2e305e2093400b801d05160bb40fe8a7b0726008c0f9860b022e146c7cb85d107b603743d694730cbe097c4298d16804715e42cd85911f2e4d94039814f226e2eb200ec0170d86459c3b580dc802f005c20381f305e20b8c00e8f1b1e26322408b851b1f26347c78b8c51044208a410a8ec31dfe029c76d401d802e4e4c00e85150a360b8c1788c892416045c7c980b5049a0454011804b0121029e129825b06ba4cfa048c51b1481012e23a8dcd08e22ee492c86651a4a3ddc347862280473e4c6938dc9009611cc6e680231e81012e7c98b8b098e3d3412f8c031a2d008e8f88561257a091200ec0170bca0bc479c8117022a145428d8d291b96007423a8f4f2a061ef200ecb8b098e3d5412f8ecf040e08847728ba11e9d005e0f9824d05e20b8c17680e7012216f42f381cb0046012c69480a7173a005c79c851b0bfe09d47a2820d0236065c5b98b0d17221b9454b401783e602442de804b05e2029c5ce81cb00460b8c073824d1a5203ac00b8ecf04be04147aa4017803a005c1108f4e814f072c17182f101ce029c79c84c109863d541328dca814f093404885e30bce008c0e585bf05c60bc407380b5022a17fc6e58275041a131c0bd835f1eaa0d8c464407984c60f1a025c5150155008e0e580910b7a0b8c17880e7047e0444085873d047601e4092810b0222045c0758f391b9637e412080230986024c74180a700961f3c3f5423b83e602442de8117015604440e585e305c60bc407392771e72372c79584c308ae2e2a0e5c2e305e2039c0f98f1a8237046c3c693488237046c0e584831b2e11d4857409185c60bc407381f31e363174048823b1e160a1c79c811705090a1e7858c5d05c608fc12082859a520844772936d00c60dac1b7913310ba46aa120c0eb0222042c02b8dcb1bf2008c2618093014e1fac3f7916f10be23347a788d122660a1a11dc09103e60b8c17880e71e36093405a82ed047e03ac11d8f3904820444085952f1b9637e477280230986024c05387eb0fde45bc42f88cd1e9e2344142424185c60bc407382ed016a09340f9809104763c6c79c8d2908de026c1478e2103263d142cd8591052d08ee1bf80e7022e043c28d8d2904820a44241823b051e1644710829789ba03ba148cf4503263884147c141072e3cf2120d0e707fa063e6a183a6812307cc17182f101ce3c6c126823f1d06063c78580910482043c93f418f81d6063c0c3818b1e8a388469481170222042c79c8dcb1bf2008c2618093014e1fac3f7916f10be23347a78f8b11a20a1e7728285a54a3caa120c2e305e2039c74181f31e36093405a8091022e146c13a8d290c021e441208f4f08ea4c340a08397150d0a0e245927683e70a0c0f9860a84eb3d14694818d1d0508367a28f0b032e34a20f9c59b05060834088803103e610da106c28304ea0b8c106843725ae16e2141c2830a2a180419c42838a2a146c08b824d05061f4c06342838a2a146c08b8275049a02d421b803b237205fc1b48435227a4e6213ac283021e145428d90e703aa0ef413a4283a33e1932140cfa3087a10d401d859b02fd09e6001843a84ef15848e0820084d73c7481d8eab205509563fd91a5133d09467a082512122153475a42518a92152c75c424f8b3645d42dc843a849b02d44ba4249876632ea123d1b7238108061008bf122723da2084cbe70211091674081851c39090674181851c4108f675b8eb508ae3ac211dcda70f22525211bc52f029a2a82065c39307162d42063c74b018e) (ReplayFast.packedGroup 6 0x4ed43d58313076e2cf448e80ab004e014a048c0250032024494140d580321acc11d872a817b00942cd801901a9025601281fb0b36174400c80bd0c12025406ac435283a475c94140bd817a004c012865702f600fc0fd859b011a4d046a185d10c12050404a8975015a3aa4a7f80cb09ee03ea05ec013004a07ec2cd8657007e4d046a18bd3198251849b5878b011a02b410088c710b102b60a080bf12ea05ec54380ef032636aa01fc0250a3e182c00980251a86174401f8c2107aa0e9a01fc013004a166c28f8657017a4d046a185d1003200fc3d68cb70f5607cc4ba878b0e660bac9b5806302f6088406d885324ee34e2031c025008b350c0a0403f802600942cd851f0cae02f49a08d43003200fc39587330d6650743d182eb12ea1e54919936b1a7205040bd91bd01b6088201fc025076a19dc3c5878525064ed43a185bb0149008e1c58b208027004c35686a1182600942e8803f00464e4402280ad0cee1e2c3c893b50f560c441d9837506ee018c08f40ad8026009435980450b365074011851f2722195c01f80d5030202b206ac023004a083c9c881410046004c012851f00321ccc17586ad0d42304c2e8804500da214c359859b283a4e444ba80d51482036e11b80b3030e099a06ac02300261ad410780250a3e006439982eb0d5a1a8460985d1008a01b442986b30b3650749b5939112ea195c01f878f015a08047c09237016626f408d8dfa8167044408140ad804a01142cd8a4080db20cc056404580464ccc012402380261ab4350802500da02cc35986b5017e00fc609820f0c560064011804507360bd405591a101ca023407940458f36166c2c892f30089008e00986ad0d42009403680230167167c151402387f601b401285d100261ab43508c130d6a1acc10780b30e4e0ba432b91a10c1618240228c210b760ed431393b5048207dc011844c8167004c359806d0d6a00942e8820f00321ccc8d0930d2802023438f824680db00942e880130e4619dc9da86270b76182201fc0250ba2004c35686a118261ad4359820f0032179c34380bd07fa050405f803f0d021c8c33b8c17227a180c9da810b0f161e4418987bb2ae21eac64283b7167900fe00986b3004a1a1c1078141017a06a435a801926d600fc48e82f50e66319ca00808d00da03bc9ef8853116501b605f8e431b6238f40368cf68157050406680b2807f02ac01280bd00261acc35a80bf041e1a1c0a083fd0bce174435686a11826006401f873318ce500408580d50f564bf406d40d5807e06fc00986ad0d42304c00c87470f464ed41ac823901a900fe009820f0d6a4dac01280bd0d6602fc343814107fa179c2e886ad0d42304c00c87270c06166c61091d3283a00fc06d8365052a075a06dc3b707fa20cc06d82b4816702fc48e82f51c9239147238db10f660dca055c025017a004c35986b50d0e083c0d486ad0d42304c3cd859b0b220116a0e87950f3625d40a0936b011a011406680a3015601ce0398a40815733d410f8d02814702fc6d98cf91ca6392c036c475032501160468975004e02fc4ba806d10b2527c67688c72896064a013c39307222862009c20f0c560064013801326824a1c99285b71862304c022839d028202ac7138e2100021ecc09440458032009c0099287047a4c942db8c310c4619dc395876318261e6c9a0864f041e02cc0a080ab0249009e0ba801905d600940ff851f25061eb4395878d0275004e11e8175041e00640139461248a32dc11d83b507660edc39592bf0a26143c3118013039a3f040a080ab023a01c4679402782021eb42e881e7008a1d3400c80270e56083c05180b3054504060f3823d008a1d343118019004e1cac0ba820f076a0ecc1ea87a5039a028c17a824103ee1464011930d0899028e05f8013014604020e6c1cd05e9011600c80270e5602fc10792830026028c080839d008904060a0810083cf0064013872b02ea079c16487a7076e554a0f3c1ff004a00643d680270e56083c28c81e6848f050405f8da701de091a0f3c619076e1a542de81e70c0e167c3c78808848f064c6d64027847a05d410780190cfa1ca433b862325e60bd401385090ba24a0c34a878b24f908f63a386270b6a1e9a013d2f5002602fc013417582ea009211dc6770cfa00649d68cb70e8e0edc4d7417580321cb433b867d0ba24a0c3d687470f160edc311869502ab16f4303413b8f161dfc1da83b3124d04964ba8e1307260e440aa411d811a004c09d806d19e504066d680ab8156047200cc019004900a68db91be803300a430580190e2e1e2c94140198b3600a432b92591482166c00c93ad250650742cf80290cae080404680bd048e167c2cd8019275a4a0ca0e80290402023405e8d4326824dac7c0871b0d421ab40a089750cae040408889bd023708dc0a78175182604942a8811b064229fa080c237299e04043c48125020626f410d855120f104460888e6308ae396a088c461022108de11e8eb71d5e116c7594175846e08f2088c46d1ca900660148d430cae166c2cf874d049a00640ba85d10e361eb45e9925926820bd405e823b022218241008095086908ee0f382f50b3e05042cd92590f1e1e0412782011f02060493d883312ea08ec08041758ba21c6c0ba86e7086a00dc70041758ba21c6c8e680ef028225d45e9934105ea02f470f81751c32))))) (q (q (q (ReplayFast.packedGroup 6 0x7943cd407f83ca1e72022c1e500fe0fd45fd804480ff19ec340808f01ba0be2037c06f148101d6397807512bd019e3068278809719b403385e308a500e616c82dd05862c22014c0250166146c01c8029265e49da014c0250052167c05980250072146c02592bd2405012e0128d4307b607fc01280b30a2a00e401487ab0f1625d4025851b0206043403f8a41002e049405b81f5017502de0148125004a02cc28a8975009607fc1ed87ab0a3600e4081807f14824d0400b80b726aa02ee2c8817b01a602ec08e8e1508b6385a08ec20d030e39d42058e8881a705c405d8ef51c3a102c10640b781ce290408e811f016e034a08fc0e71e9e039c0fe838f1ea621ac5a3411d81ce02ec08e81fd071e2d1c43586f91df904767108f5f10d6077a05dc1351481012e0ff83db0166009401487ad0d5217fc28a8039002e044ca2b810d21ce07441fe81a7265e012a05bce53207e410437e81de8097012c6208130805302cc01c810d0226009400b8029023a02dc2f390e707fa2b2205bc029007204745f0802501662f7c1ed85150a36040c086811300fe29049a081ff002e08fc09b85bd0e7a1eb408f80770356078409c812b017602dc1de823303fa2e8ca968b790852408c7f3820b1f7d047e01280450051047601281ff271900a6012932f004a02cc01c8bdf07b6145428d810300fe29049a081ff002e08fc3d687ab0c0e16ec014811d034a047c1198259253654b405b81fd16f210a48118fe7042e3e2208fc039016600940ff83db0f5a005c6a180ba823b01dc03e81b502660472014c029004a02cc28a8975007207fc1ed87ab0a36040c52091a30f1a350c08f4029804a02cc01c81ff0c0e179c28d8028823f05cc4de8583203d040e01880ee8097015c768915502f100e608f8103004a0f6c0a985e702d200e46a18231009505a60dd817f12e9054e0ff80250c0e047e09d8103004a02cc28a81ff002e0f6c2ff87ad0f561a5c3548007023e171c8b1855b0a6a04b40d8813d812225d209dd32f0049040e012813b269100e600b80390206237209dc1ff004a02cc28d83db0a2a07cc092813b0bc629046a1878d0d36113497880c5004f4af4013413b83fe00940928606826f106401241298366009a092c1ff07b6308208fc4d7096a027408c407f804a02cc28d851503fe005c1ed8cc1011e44141de8bcb023a01fc0589327220a0fcc66081a9148225d461086070bc605ec0638335027a0044226947280ff0f6c05980251982005c0479105077a047498581a904da0464199807f2541047600b8113084a09b208dcf3929ae3bc208ac00d0022022a088d03f20621bfc7eb40db81b62902085c28b029e4d92081c017016244ac03f4101a88a0092059c02507b607fc0598c210c1501a603484ad148102ce0128d4326be1d8c4ba865726924a1c06e934101661e2c30540b3802e023c14080b3244e19a43cd859b24ee3522059c183028202cc520859b02dd03fe27a8a4081e703fc0798fd281ff1c4437c9032816702cc25c81df041a13d4a6294cf08165342079c6f71fb103be92981ed087103b65208e311e41037e942827081b704549ce8d6108c6406a00ec4ab003a290206ac0ff087503466d38a40817f4c1401240bd894e080452040ad8d362902055c4291481028e6a180248037006c38487011de9006e77e87051ea500662f19382802700942e8801b0b3e004c00c86770f0e1e3494187ab0e464ed4068860280a7112c30f861d00a5025621a941d026d006600d80130156028c01285d10b3e4e449a08d43261a294c062801925061d343c18435012a1a6c0d28f1d203d025605f81931b8e08ac6e14019804a4d0405f860b28021c9c9b58019032637246de821b1b8100662be901e8027004c01285d10036167c9a08d430d164c34305809524ba1e6c44980190e4e221a00cc025003602549c8934100322f4c39682f5002600942e887ad076e0ecc00d859f012a4974986868b0f36224c05193910d0e350c00c82b527da45dc0a28c9e812b009400d859f0ba2181c2de860b003219f433b87230ba20252055c0a30886009204ad2830f5a1d1c1db86bc807f352c2a68d0a803700948d08013004a174400d80ab19821e3c01f934128c21e0c3c681a91a86092c986808d02f602b404a88c50d3502ae00d8013031e0092051d1a1004902564ba8141012a028c05581971a0611c467d40ab9cda340423a8e58814702fc4ba80cd00de028c0768d9919de344c1a980de8147062429d8d0c812b02fc4ba814101de064c0c68db680a7113400780112ad1009e06389748037009c01285130ba2014c00d80a3012a0ce46a1814112ea146401f9341011a024424182468147004c01285d100321c8c33b87290f5a0ecc0a94095804e00946a1803f0a32096a029c027004a2f4c393808e8037014c0128d430282004c01285e7037e009c28989750a3200fc2e8930d0c0e006c0488c4118960ecc3d687ab0d421ed2048d4ff032a05a200dc01b11ee0742029c013004a009c4ba8519007e350c2e8930d14a605ec0a0808d29fe05a43698151029e0e3c53e402781aa25d401f80252682350c0fd859b011a02540d480bd00a6009c0a0897501460334077806f113d014e01f8025012a4d0406a80bf03f602f42cd8d430282024408585d102ee06a40468975003219dc3c587850e4a) (ReplayFast.packedGroup 6 0x23a03fc10700fd034e83781171b4902ce06980b2854f1c2415340238726008a161cd511aa604e46ac42c19fa2353c0bb8fd681c7038c16d895e857f05d40b981351a363bd45e88eec857b173c91c4273804a09cc24f871d0577196c34192dd10420a1a139d3cb04e60ae628d802484e73c647a681391e51022e90e861724ee016c01792e903d6022c185859302aa078212dc2b904b609cc0b9904a8573417c856813921050ade2cd879c856b06540cb8b9c85170a2c789428f851e3f7a126c24d20b50ace37990b9213204d483a42a78de63d7a152cfe91fee04d480542a3a16a425409a9070853f3f947f8813520090a7611b8d251e42054c7924237846e06c40ba8f10852f3fcc7f38135200d0a463d98f3a848f091c7f6428f9aaa054c7f5428b9a46054c7914287a2ce036464442859a3e05c47884281952605345aa40178276005c52942759a3e063c69341f79a0605bc67e41699c3238740958cf282af05a40ab8193031e35a20b4d01d1aca067481841579ac204ac810411782a6424a087ceb703263ac2039c073034e362a062c0ab1e25005e00980a3002d02963c888f0802f005c0ab8a36802f02940628017056e513c29590cd119e21341c4838f284a2d1c3e4810f004a2f1450b410f871e289a052c0a513d503be0a98eb2818b0094062859f12e903160129379004a25d4062820b03ee07ec28d81170a3e043c3f6816902ae03740128bdf01de231c04a80ac81df0fec14080ad087209d40774281a61e496497890f882d3002422680ad00760e740b441f7804a182c01281570a36147c087950301ba0fec5e2839d25ba4d3c15a81f70d0618e443742799d2234541038e98847708ec09981711af108ee6c3819320a508be0c7819d1b19082e10c897483db418482681751ae5031601289750b3e009499780c4820309e4080817302ee3652080cd810262420a062c101004a0254012801712ea08bc08081fb022e147c0628bdf0ba207b4140820b050a0a1c11d8131033a411a11dc23b1af90a1e0b98177027235ba142c285050e364c09a8d70850f00140a9905c850b412484081b11afd0a063c6956f0d0604743d3420b841642446c2819d20a103161d180c484f336748568175211509de6978f2102a63cc2083c1070b8d08be09d822f12e909d61db88c1056908be012859f014a028c9af8117037208bc0b4427384b641a2052c0250bce029405f815701b909b607f8b7884cf34940b98d208473349c11c8d2484cb3c8479f81331e61098e96b8f830245093e12782631e2e04cc7934263831e05bc788425fa062407409c902884b7066409a908a84a70234632424f9e463c4c09c8f34849b36440a9907e8497023406842479aae054c7f041e582ea04d46a841d783ca075c09c81991fd909061d991f6847f1e1c74741db8026076a11eca5303123492011c255234a008a11dcd6b033235fa11cc1991a3d076e16c81da846f348409a8d1e846306940158c9e845b35dc0998d84837b416483e81531b1d026604c81bc841b3cd40ce8f128417082c0b9813520d9082e858813920c9051619b81448407080401d888883e30b641678ace83b70b745c041cf81562de20dec4d3096906ae004843a820b0414a1741a9a4ee546c09041a39e1634a40c58e8282af0094aac820b05e60b9c00b82b7111a33045e981a901464cbc97980e70e8a4b7c34b820d034608c40d581bd039e177c0c0852d02ae0c0c1f381f107060d5441d883f104620d444193670aaa1d7457741cf95d24f645d341ab932a076c0e781ab14dd076e1f38a73045a076c101838318e631dc18c423194fe2d245a186c906b5068e96f81a316462d945658181034e076c7cf878b1f3108360128cc125e64cbc44682f30b121e045b38bab069a2e92105c2e7141d072e2cd934a835f01bc68341aba7b2076c63941a5839600940d281af073a06ac01884370876173c30d86170d1648740f9877d041506ae0d78025034a06ac10682210f06294c115cbc1265908867119062841b06bc0e5820d04020e8c2a380c4839700940d281af035607d4529860b0926121c74787830396388c82294a4841f070c0e0952a841b00940d7820d093e182a0e5cf4703963a12106c025034a06bc3c3820d0c0e2f0493a820a841b178ca2e820b9d1e294a100c2011e4e3d0409a8f16840308040b981991e21080679281391e2907d62f1860b233a121c65a41f38bc615bc2da860683db18443c1928328321b04310877c83cf0f5c13941558b6e05520f2cfe31fde04d480141d79fc205cc7ee40e38072038c495415f82be3a020e6c4550ce9056622a8158836311cc52041a78ce629020cec475148106662388a4080e301c4520419789ee29020cac5011481064e2378a40831f11b4520418d88f229020c4c583148106062be8a4082ef11a4520417588ce29020b9c465148105c62318a4082df1184520415388ba290209cc45b148104d622c8a408267115c520413188fa2902095c47b1481044623b8a4081e703cc0884045aab20112092c7c91961038e16180e2814b0294012411f8ace1cfa07cc63b01f1047630e861700521b02081ca41033a44f40cc40dd85ee005c17e40d39d3e152c2a48ea2817718042ff92d081673a6c74f854d1fe901fe34985c6808b0114821859b00fe02cc05bc4a9003a143434240b38ad6)) (q (ReplayFast.packedGroup 6 0x9ee15c85c704d2044c08480d084d30afc15c92d684cf349c7a081751e4d09766d2815320dd019e0338a5884b339f412c8e7a84b702ac5444259826639e211ace5b025633ea0b6cf4d1e6e05bc7944109821225d2016cbe1088e00b41fe816d0ac508be7ef8fe302de3f7207ac0f51cd1089e6888d0d031e3452109cda1045e35d2101cfeb02723f7a0d8d0031aae05dc7f6416b9b3242c40bb908682bb46dc8b4415984723d040d88f16824304047a085491e4d0406133813102ee3c9207ace5f0272395a078c01724ea0974090408982b2005c0fd852501260574330865b0cba187430b861f01ba0bfc11380f114a63a3c044816b0439022608081a521a2022407a8c1c83eb054c6cb41cd83ea42120aec1cd02b20c2c1d286610cb6005c024833521d61d8c0ae408980ae0a8404441cd839a08720fac1ed0362360a0e6c159074a073443781e1a59206ea0e6c0170062069464f92c910dd05ae11992570cc2196ca00926f259a002c00482491905057600b82f90ffa0fd487941598e5207ea082c2ed0126058207cc0930661019e3648a0e809b0ba4033804d03f5019e17482ed00ae016c19c85b502c1013603381a505d20134040802d01f204147268e4b1ca223440cc8e52820b3bfc29d8f0481f306940268081188600bc07c88c511a22f3a07cc02f1d8a020462180f92a0e081476e40f9834a02041748202809b0bb4174804d0112121c24f80f91e4e019c78881830a8e0ba40d28067033e04140b582ed009a022479286290a76056443e88af042638e4719924f0c96399c0e686ed044a087c7328e3f19be38b2082d01b205614ec72640f985da0ba4026808905d207d2033c03101f21924187806681f30bb4174804d17123b1407c82ed05d201345c481a51e0103e607c82ed05d201345c4821f1e4d02be5ec92d5015e0af2080c00b001e0222064cfd11aa608447d440a18a5647f204ac093038643c2042c01705fd020e08089130e0a1bcc84681751b3d01f603b8095015901de0fd807d010a0694026946f022e0afc03b808305da113400b8b8101920414100407d857e045c04281a5009a51bc03e808319420bb417185bd0576071434186610cba02845c08017055e0b5c13d8001046a2c743ae8b02810b0694042815d038b18e4410879682bb005c0418077009a0bb422682bf00fa02148e2811705760b8404b81a528de32843418661002e0abc01481c505a20b1455740a1822601f40418ca1034a49541bc80a102ba268a04bc297053e1bbc1524085834a0134a37811300fa020c6508117057e01dc16182e30b7e16f42dd8097023a447412d82cb22f20cec974936904d209640f0873d010a501219dc01711ad0b2e08b82bf023a005c16583fb0d1a53ac360425b834a18fc0be4097834a013403e8083057e01dc176844d002e025c0eb84390c8a05f204bc04d01060afc03b82ed089a3e0c12d87090e0a424c859813520dd009604b8024857b0af401242bb85760092143c287004905f60be8024856f0adc0124095812a00920e5c1cb004907d60fa802483e707cc012422b8456009219cd48900490cd62118024820b0414012404b80960092022c045004902de05b8024817702ec0124333a68e00920aac1550049089e113802480330064012409b813600920e2c1c5004907760ee802480cf019c01241f983f20092198d32d00490cbeab2802481b30364012432d8c0a0092195d21500490ca68b3802481e303c40124327865e0092020c0410049000e001802486473af40124321a7f2009218ecbc500490c6ea998024863343540124317aaae009218ad45b00490c4e318802486233304012430f990e0092185d35f00490c265e18024860f2f4c0124305a6920092181d30d00490c0698e802485fb49fc01242f78c1a00920eac1d500490bce8c6802485e3467c01242ef899a0092176c5e300490bae2ff802485d3164c01242e78b220092172c59d00490b8e2f280248587179c01242bf8a2a009213fc513004909b6286802484c7182401241618c0e0092075c6030049033e30080248127173c012408b84da2e02026c02522460694041807d0116013478082c31e090136012808b22460694041807d002e0afc792804d1e66098c0998f14809b009400b851f1942044c0268bd126c501360128dc71bee024c792804d002e3bcc075820102c20aec7a2827f019e1fd4458888f1e860b8608e8be8857f00940459123010601f400b82bf1dde0b8410080292526085c76242e19dde2f441128f26857f020c00b82bf026a3e0c0b0408b91a20094041860b004a005c88c808b22d90b5e78282d7058705cc09a8eff238a3c1a15ac671058605dc0ce8fdc816b009433385cf27e602d43114255804a4e4c0b3c0250b9e196c0b3424d8b360092011c02304a9091e7828e770a963c0211bc2b5049a2552056c4a90159088e3328061889e005c02d806083cb091c17081e51fb9087611b8d251e4a054c78a40e981d23afc10e8fa681d334d411180e885c3091c0f281b11aa50876102821d1a7d0b7600b8efc85b349bc091c0170062048a16bd2771e010b4e0998d0e859f04c47f7409d918a345a04bc09d012e4422166ce9d0e1a3a82126c0ff056a257a11dc23b0499048e01b81228597005c08688ee859334743c88d24858f3fdc09c8fe8822f147c0124107802e) (q (ReplayFast.packedGroup 6 0x5c473440f5843203d40ba81bd0f1e09120dec0f511964b348d5411992ea08dc08c8d2282eb072c26f8174823f171c915811f0f29018605f80610256397a07bc2ff01ee03720d8c31d05ce06f40fc81b0837b03d40498437043255b20d8c1b101ea0864ab6950a836303d401b92d70876186c2ad82e7037a138416181b0837b06fc0d8c21902f503d62b0824e8183030407a410f844e043c0ce812b1d5d06ae1698d0c835335946b1816f1ad105d68db816d8586098a09fc13f04bd046e003801702360a3a09ac007002e3bc477781331dd9020e0038017026a020a0acc2850266064c6904135845e04cc0c78fee80b7016c09a413f827e04cc0c7902c82ab3bfc0998f00828f0d0c1a283d725d504fe810816f203504d6003801724ea498c399412d99b6047604982628237046c09981931aa5046e6a881711fb9046670c81911e05045e51b81df05aa27f2089c0a5019903b606782eb0fa600ec26783250b8e186c076812d05d214d2086c78b0489040e06782eb086e10d4005861b0c32156c97f40ed807650fa06cc21903721e1c11540d7889a112c30b81aa81a7033c17584cf0b8e155c05840c1818205bc0c78e548183398c0998e5a817f07dc67f40a98066023204fc01723a5025e04b8d8502e6368a04bc17502624242045c111031a368a03ec1bd045a064c0b890508037295c003801700660b9c0d4807d02460b640e5801b02d9020e003801704063fea03ec03305ce001c00b81a904ca01f404b87130116020c7764097800e093c00b82bb023501f6003801700660b9c0d4824f04aa01f408d40838066001c00b84270266099412794850f223c0203ec007002e00cc17381a901260cac10a826480c305dc0b78cfe806b001c1854033800e07ea014c1130361001e08b82b900520aec0038117057e0ae41708028801f00cc14e400780520ae415f800f086a04fc00b8007006a018403e90171fca1e440478f09039d01f6030813f002e01f43778ef880fb0b74030c13f054e04fc7aa86fd1eb100d604b803500c21bf41514061a12e41cc09a90b6806b1c2415940078052001c00b88d123660462014c13f002e00d4014806102aa020c04f900c80c300a401a82b9057e003c21a813f002e0184041807d0182367483481532115020e04f90bd0dfa42ea03ec2b9057e003c21a8029027e005c00d827280c300d400b8ef48053005c0078029027e21ac7a9803585720afc0078435027e045c00b80350d2e047401480d700c20b1c37c80a880530afc014939e806b04fc15c801700fa020c1398155056a1c3c01a4083827e0ae400b87010e0a0554163407d827e005c04f813f002e01f486086f9202d01f638786f52029003e00b813f022e003c4608083013e01f430b82bf057202fc06b80d31e9d035e38786f5202a50047f3819d0272356c90e8ff281a71bf4808900d0f6650047f180ab173d02fe0418f53002e04fc08b800f1182020c04f8617057202fc37c90172802018416340bf802e04fc08b800f1182020c04f861705724304a008061015341d409c9098813f027c05486ed0e0a4062054c09f217e1bcc809409f8dde1c24380900e810718dc31c824480ff0504048407d822e003c46086190c3604fc00382bf0572005c041807f280210dc03e800d017e034a03fc8210106045c00788c100fd020e30b8060801f186430b811705c6003c14387c3076607fc0a3407f827e0ae400b886b01d901f689e8f830106040a007c00f019e055403e400f802e0ae408b8c89013e035c15f800f22920a1c008840305c6186c00380a900fa04648ca83c1076e0f1403f80bf8ab214d2054d11924b20aac1e28564813f0ae48f88007002e02a408b8c89080602fc30c861b057e01f4143831d0f1208641a480d9021a056425a809f24a1056630d8007002e02a415c91f100fa045c1438789191202fc10c834901b20b9c06782e30b8e045429a40d9843225d41738007057e005c08c8091190202ea03ec07d022e322415c80d91042080203ec117191202fc1718007057e0ae400b913d1f061f4c21b800b0012452405491f102b2171c14380cf00fa0d24094415985720afc21b800d0c3604ec29a4155800e0ae4111413f822e295a089c11302ea0b3a089cd5302e6356203ec007057e0ae400b807d05d210d421b861b0c32003429a80d280c3001c15c806081a70bac067800b001212d405485c6804f054c16440078572044c134800705da0bac013945d043900ce37e8032804f001c175826902260ae404c400784d2044c15c8007019e08740138099847205640ce81311e29009e89292c503de009a003c2b9000e026430e815501a60b9c22540d3800e026430e8619022609a408b82b90d06034201ac0352126414c0ce8d86806707340f6813503e9001e18180d3000e09a408981170572517410e8033213e156a019c0d3057209a4089945d043a086415c82690226034ca2e821d000e25d43c88091006650fa069c0070b8609a408982b902c203442ae80b081831c2438280d28163112c226861f002214d201ac25d027205dc6bc40078b8e001c34b8161002e171c0038117018202c401a8c63189a311c38482428183078c00b85c707720f140e182bf018209bc0e08219027e09ec0f5879107720f0c7c841e3802e171c1dc83c503860afc060826f038218f40f192e70432) (ReplayFast.packedGroup 6 0xb9c00d8219004605b40bd40238026009c0118661049a002c0108be90259008e01387850f1600840118375076a4922011c0270f1600841d99248803701041268219011a0084005801b03f2530200dc021004e0104173824d28ba1e143c58093001601fc10c802b246e098c00d83790b76336c351830d00460554781404185ce0934013945d0016010c06d80ef0316061c7548cfd026633ea013c00b049a009c05e8561021e01541054027801609341738283049d0086005824d05ce08644ba802700ba011c02080cf00420a0c02ac157031609d46914041804e0b9c141804105d601740238027043225d412682e700a6313c0c58bb88083009c12682e7261e016c02a805d008e09341738027118e08644ba800b008201f40df82c300a501f60ab818b06f208a403a80ff015635b203ac15b16d60534554405b82da015402e8047049a0b9c013821912ea002c98788c706f208a403a805b002e352203aca53075a065c0624061860a483c122405d849a15840134021849a0b9c01388c70f0a0de44619275043225d403f80cf257a03c4a7f80211d51011e1738047049a517401340558346009a023c027001609341738041021e0bac0678c2d00a5010601382e70505009e1268041004e002c12c8047043225d402a805d0f0a002c021807480bb0b9c529405580c20104013821912ea0934173807d00aa0cbc1fe881d00ba3c0202ac2e7008e1e143c58027043225d41268055015608a203ec21912ea09340a78151011e096c023824d00fe002c10c897500821e14030809101b608ec03e818b0816154408d80211af5024602382190f0a1e2c013807f049a045419791ff00020eec2a8814700463c02047c0470f0a1e2c013805480eb01d42a8901b030e395203ad025030e3972030c0410136011c3c2878b004e08644ba807f00c201543694061808e1e143c58027043225d403f82e70502015625b8332808f0104005824d049d0106003824d005b004c29240278086009c10c824d001625d4016803701a21e2c08581911a5614fc68f4027849a002c016803701a215e477f80271e0100de00380cc805b08641268041011a0104173803717c20b0c0164037802e010410c8975001601fc1268037027e4a8c02380a500aa28dc25c8f010dc6520c02ec1331e0501567278e4b0266393201bc00b00fe093409a803704c9011e126802b2381010e10c8062808309340058159049a002c1454037881628da010c0cb032e03ea005c021049a0b9c10c8037280203b40058041008e0434021404792ea3e0c0484043806e033c175802105ce133c2e38043001a14d49b9873b0f29010e12680468083033c17591b7087610dc30d84cf0085002e01b80cf05d6008412682e700160ff40e980410206133c08f4041819e0bac126913d0c7609fc26785c72112156a005c03705d6001c12682e70432002c03a926e801708641268037000e0bac0208e932802023c966807f05ce015402e800b001255b4995405d806e033c12682e7043210ec37384370f2a133c30890e523a201749c54055a1a60bf40ea831507760924ab68647123a0bd401182c0808300c402a4037849a00dc1618113008206c48e8404184320b9c01b8061058603540208075aada07440e984012499010610c82e7049a008401b811900c20b0c08980d5011e4b3403f843b0dce4d2c21b8345008204744608123223e1a9412482fb04a601d2091c087004605ba08ec0930c360b0c26a84e118fe156c29a8401277a074208cc2c3259a00ec96487d308764d2c30d8119259e138208cc09324720c64a21814080c300dc1618113049a0182089c24d023a44f2030c2c307fa02fc0e9403784320354047824d259a0b9c08c8037006200ec8db93ed1f2a01840898e1719e605c470c4061849a086403089748233093421d9245086d035603f824d002e048c06a801a8043008410c8c1f049a4b3417381bf02f60ee41e1833f185a3054623897f189d041e5298c2d122a314a010c3b9037e09341738219020e46dc010410787720efc1e183770f020cca047c2e7049a035a03fc24d05ce046406b81a9020e0334047807f049a050c08741a98232068e173824d28b9050e08c8107019a023c03f821905ce25d4126831101461e2c0ab81870316050c754819599f6063c68141438286113208cc107019a01fc08c8195017903be0d18eaf01de34420d1c1ab02e2064c7564119823206563c58310823309349668107019a023c03f821912ea0184964814122fe0f4466840cd8432093404640b983be0654066408f8432093405c808f002e023205cc21900fe09341738013011e02e400b81410232024c13182c302ef4bcc0bd407f87aa01fa085ce151c2e054c679407f80fe0b9c10c841f26320fdc0bd40b985ce08649b781c702f501fe10c8975049a02e400383f5083e02341e8807e8173001c12680130a4a033c10c897502ee042ca4782ef0ed64ddc0a091e119124f1c1e9809122ea02e4276410b85ce09341898013000e0864085897482ef0c4c009800704320b9c4ba824d0636042e04680e70346042c0d78fb482eb39ac734870f1c8103d66898d0d03323452030c0f500c105be0d4816f205204ac816416f82ee05c481840f581ea3aa40c2819102e23a9a07ac06103523aa40c38d1502de343a05fc2e701e9018605f80611cc6)))) (q (q (ReplayFast.packedGroup 6 0x83c24c82f3004a0abc12082ab02ce0eec13e4025804a4342022c04100260aec15782ad080243aa01fc029002a0024008800b04da00fc044814a807f09b40208009012600fc19090ea807f004c13682bb004202140208049001203dc1188248806b354c2a48d5c805300a4005402b8082008400981f1007d00a600a801104da002410e801304da540c004863b0d061984014857314a63a34015812704d607642a68549040a3a5a015c4d90f1a0912014c26d0012024c014839d06620c84150926e805309b4009863b0d061984004808901d100560048011002a00a400e84db015900a600a8041001200840098093005603e40d28049006a015c118826d041e0bcc8c5831f256e003406e808504c21dec0979121179d00560088029034a2f3c00a801104da00242518433005206940208013016a011400691e9008e014c10b9261009a374a029c0410026377c079804d81fa257a023c04100260894388821b12be03f46e84045802a00441368009094610cc014820f00f63d44010801301f2294c0d280dd010a0a3414982950ef6006c18f866b008e087c022826a808f03e4529800904a201160978079064500560088029009206940048015040100a601080130012007413680ad09b200a4042804107b63062014c009015a01040108013005209c4023803f868e257a016c95f05b6252200dc0930c461aac6374017812612c42fd81a12981004600880168033188c61a81e8802f010400d8019002e506c029401b8032005c88c8009008649dc98792f114a6006c53a80450a9a06640988d768033010ca2e4017802e5174176802c802f013488c80170032301c0698a7500d64c3c9788a53008a04c401f8209035a34ea035d119009a301c069810480330c3c00bd2cd009a4464049806b002e4bc42b0801880d74c3c2af801985da03aa00bc0a7001229d400c801714a500e601c80e2805b00b45f1404d80822e22016c00906110046136800a801b00240068049001201b400884931de1004601680091de6004407c927700d500b60088049001201340168ff91ff601cc0b9803108723fac30b837a809b0044004804d1f0610fc0eb40118082004c03a8a5301f20044778849f0a49004600980f90082004203ac0091de6060424f800a80e73fe47ef853b1c8101260cf8034808b29d413c854d1b463f2c1038fa0803f00d40098009037206cc0248045034e007c0398a5300ea1e1c5f18e8e80eb345c463815e80e700d400481b9073a036404e81f2809304ec01a800903720e741d181b314a64f8c005826d009201cc68b833d25aa1e4c88780ac80e7478c4628e8e80930024242823e808b00d400481b9074606cc04c821d01b24f8c4614035806a01140058487093e06941728a5302be091c03982b7067a087c93c4035801200d40d280a313b206d2016c03500590116174804d066210fc4b8402180120c2c993802100ee06940099387060e0f545fc841f07ea1ff461e876300922f3a010c3a500ea01140ee802080eb0e9403a404580fa004c1d29327038a06ec0dc804501121a0a03ec07d090a0c2a03ec65f03ba4fbc0b1406780ce295a03ac1bb008a06e2039c129034a06d2036cef31c2214ec776406b9dde05cc77a405d8202099a02dd55d1e95015600980070a49014e0048098808f00e406f81f08087024c1814041801200ca01bc64505ee4a845ea8c2f09d61412011c09702d500863cd879d261e0784056401b94ea03d40988278802f063404581110a9a345200ac033037600c464f4011846e13c4178400d89e207ea005c1fb0013004c004800b0f1e1e44126820b01460914021800d0c8245d400a81df002201ca00ac64122ea05a2008c00b0f1e010c18280a3062200243c8824d0432077c05c81170036005c095818500220b34061400d80161e3c021830501460c4410580090f2209341738219001a005414180c10172045c0414015802a065400dc1df0172045c00b92c0802b01ac0c9812b046a02e408b80171fc5003600580090f220934106800b041600243c8824d05ce0054006824e802b002c3c78043060a028c18880090f22093400a809f013600840ba801b022e3fea010c0110016010c05181ff00121e243c8824d05ce077c0608e0b118e01b403a401b8e1e1bd4101923f1ffd00561098d6d0a7e33fa008c00900161e4412680be801b3cfc7a9818f02563c848c18d2e8013002c3c7824504320b9c12682eb019e00340058283002a1134004844b0c2e10ec058879109a200442e34015889a002402981c30382042495e8014801b001c1268219011a002c3c78791049a0344a0082448017093410c800b0036001c006824b05ce093410c82830ac2113495e813c802331646288139033a314c1418bb8801b00dc01182e7049a5174005800d1e563c6c0a98d28801b006c3c28037008200340118329049a008403f800704fe08644ba8fb5002201bc37e8d1b0ec60bea01bc03700350106173824d00365174003800b0432023413b402781ca37cc1488ef8801b0934010801b04fe427c3c2802305ce0934010801b28ba1e2c10c800d004e13441224011a1fa0002006c2e7049a006c00382190b82170c2ad85350176003400880870279009e17580070126171c04a81bf077e07041e2810721d249a40bc4023849a008400d827f0575006e10580210126) (ReplayFast.packedGroup 5 0x36020800c8007003c00b80410026112c292861f0005005e0078011002e002406b8068802f49dc007c00f00150056004813680230104009909f0016000c292400f80860152006c1a50119001e0108974800b00240198525012605841718005000e294c00680310076359c0dd82a106d20484011400d80120014373843b02fa1e4c1ce8610800f00245298005280225d40038031007646dc0634007831200cc7a08f4b1e8604043808aa5010e053c02b8e7e800b0024100400380120c5c00480331212000c4ba807100120014021823c800b000c005800704da0232001c01100120054007826d0006128c00b867e80070024007826d002a0044324803d26722f6401681650006006c002801d034a012403d820f18f25084006801906e2198c15780370b7a0c9a00ccbd926720f5c00690df00420104009802b05364484337400d8082008400980dd0051001600a864917b2003c001826d0cf6006a001c00f065a000c004800f04da004400a8649185e010401080130072003400e803d01ce0062001c01517b2095c3248c2f005a4ce40498009001e09b4020802100260044027800524a2465492d82b1195600940014005802a19246178009001e09b4020802100260044002802b0039001620183bf002a4ce45ec804f005a059401e80930012003c13680410042004c0c180110932009400192b515460abc52988d507463b2c0648035000a3f6c1088fb08007000c5298481016500b6007801517b24ce401e86490126002413682f3008200448bb80e500a208cc016801d00be00bc05780e121d200fc5bd80450552006633d8018808b00241d181b7028a0d2c5de8871177d00fe1198009012613ac0f385c505320cdc61b940e805f003c004826d002a2f640168011003a19ec355402d8082024c004800f04da0bcc00a8021002601ec8c5911109d62f54015c00d004b076c016400f802a010400880251eda4b3402080090042004c056863d05761a0c01581e5001e076c4af402b80120224056402980720032012c015259a00540048013002200940158029015a18f489d868301120aba014c041001200a2015c011002a01040048013057602b4014c02f034a012464f402580820024010801301ba00e400681e4802b01040048013002a00a4024803f00b2198427780250d0618e411040258052005401f95070602010402c84ef0cc20124010801304da0204012802b010a1aac3bd8c25092d00ae0208029002a00fca83830100b213bc012808104da19848bc83fb0092003401582330d5605943bd82b1184a37fa01fc029002a010400480210026024c01f800d007200ac119804504da)) (q (ReplayFast.packedGroup 4 0x4006801305c6001407382c301ca003c3e48e250005003e000800d000a381450740018082003417180050002004c4a4895f1f6a1f240088cb2801b010417182c3000a3cec00980e701ca019c6fc400585c6296402082ed0002004c52983f1000a25244af87c9221a0034426812513fa2404027935311fd003602080050002004c4af83f10baa005a002c00d146e0b7c00282ed14a644341f880010baa28b4007884d002f43340e480118292007a007d42501420f2c0278a1e801b004c52b40058026295c3e48a36800707f46fc4001814600044ba800905da050400182c3000a0004025800905da46dc03292f108a619ec0fd84872542345a002c00112ea00241768141000a01942b592f108a619ec3c9400580120bb4001c0c7234649dc2438002800325d400480010016028c00282450282031c5708220800b0bb452980010012002c747877f12ea1e0c8d180130586001400880b6800300240fd804105da0b0c8db9161002e004c41c817b12ea002452982e304da003c006817f015a0da41b2878d0002016c1828061010a0abc0cd8026801b0bb4161800c801f0024136800f231e1e4c1b4879c802f010417682c3236e00240ae821d001249bc02e40118082028c479400f892244f2006c04126620a22001c2f1001a000c008800900b9) (q (ReplayFast.packedGroup 2 0x1bc0548d248007000400182ed00420b0c0bb800100160bac003802100c6468a001c00b05d60bb4000802105860e6c1d0817b0006121c74787830621000e161800100420bb40bd800b05d6001c0a080c68003000416189ea80030104171800500260b0c000899301ce03946fc801305c6001403340018082) (ReplayFast.packedGroup 1 0x2a0bb452982ed00020084161817700064bcc00040038082000c000800705860eb4004857f1cfd000e00582eb0002001c01080030312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33327 : (runProg 6 (evenMask 217) (s33327,get4 s33327 0) p33327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h62 h78 h80 h84 h103 h106 h124 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u42 := (R (R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103) u106 106)
  have good : Claims4 f s33327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R Z7666 u128 128),(R u1 Z3 1)⟩,⟨(R Z988 u81 81),(R (R Z5098 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1593 93),Z6126,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,Z7086,Z2472,Z2472⟩⟩,⟨⟨Z182,Z3716,Z7776,Z182⟩,⟨Z1167,Z5243,Z1167,Z1167⟩,⟨Z1848,Z6406,Z1848,Z1848⟩,⟨(R u124 Z2671 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4756 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨Z2049,Z6757,Z2049,Z2049⟩,⟨Z2851,(R (R Z7435 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z564,Z4925,Z564,Z564⟩,⟨Z1414,(R (R Z5728 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2249,Z6851,Z2249,Z2249⟩,⟨(R u124 Z3081 124),Z7522,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,Z7691,(R u1 Z41 1)⟩,⟨(R u20 Z1005 20),(R (R Z5121 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6198,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3764,Z7804,Z244⟩,⟨Z1190,Z5279,Z1190,Z1190⟩,⟨Z1864,Z6482,Z1864,Z1864⟩,⟨(R u126 Z2762 126),Z7337,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4802,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,Z5587,Z1327,Z1327⟩,⟨(R Z2077 u103 103),(R (R Z6784 u16 16) u80 80),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2876,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z594,Z4982,Z594,Z594⟩,⟨(R u124 Z1452 124),Z5807,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2288 124),Z6871,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u126 Z3201 126),Z7555,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7722 u128 128),Z88⟩,⟨Z1107,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),Z1107,Z1107⟩,⟨(R (R Z1786 u33 33) u39 39),Z6282,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2554 113),Z7230,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3829,(R Z7845 u128 128),(R Z298 u78 78)⟩,⟨(R u20 Z1206 20),Z5437,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1936,(R Z6566 u128 128),Z1936,Z1936⟩,⟨Z2783,(R (R Z7400 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4839,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1355,Z5624,Z1355,Z1355⟩,⟨(R u42 Z2157 42),Z6807,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u113 Z2934 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5016,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5986,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7596 u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7750,(R u65 Z127 65)⟩,⟨Z1135,(R (R Z5189 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1824,(R (R Z6342 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7258,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3886,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1229,Z5475,Z1229,Z1229⟩,⟨Z1968,Z6694,Z1968,Z1968⟩,⟨(R Z2834 u103 103),(R (R Z7416 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z543,(R (R Z4882 u39 39) u103 103),Z543,Z543⟩,⟨Z1391,Z5674,Z1391,Z1391⟩,⟨Z2224,Z6829,Z2224,Z2224⟩,⟨(R Z3023 u60 60),(R (R Z7486 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z926,(R (R Z5060 u14 14) u78 78),Z926,Z926⟩,⟨(R u29 Z1555 29),Z6050,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z6991 u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,Z7645,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7671,(R u65 Z19 65)⟩,⟨(R u20 Z993 20),(R (R Z5104 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1606,Z6146,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7173 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3729,(R Z7781 u128 128),(R Z190 u84 84)⟩,⟨Z1172,Z5249,Z1172,Z1172⟩,⟨Z1852,Z6422,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103),Z383,Z383⟩,⟨(R u93 Z1281 93),Z5538,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2055 u39 39),Z6765,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2855,(R (R Z7439 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z569,Z4933,Z569,Z569⟩,⟨Z1419,Z5743,Z1419,Z1419⟩,⟨(R u42 Z2257 42),Z6856,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u124 Z3088 124),Z7527,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z7697,(R u1 Z45 1)⟩,⟨(R u20 Z1009 20),(R (R Z5127 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u42 Z1723 42),(R Z6229 u128 128),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2525 49),Z7202,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3793,(R Z7811 u128 128),(R Z273 u14 14)⟩,⟨Z1194,Z5299,Z1194,Z1194⟩,⟨Z1868,Z6498,Z1868,Z1868⟩,⟨(R u126 Z2769 126),Z7345,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4812,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5597,Z1341,Z1341⟩,⟨(R Z2081 u103 103),(R (R Z6789 u16 16) u80 80),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2885,(R (R Z7456 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z601,Z4991,Z601,Z601⟩,⟨(R u29 Z1468 29),(R (R Z5828 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6887,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7569,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7735,(R u1 Z92 1)⟩,⟨Z1116,(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),Z1116,Z1116⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z6297 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2558 113),(R Z7237 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z305,Z3856,Z305,Z305⟩,⟨Z1210,Z5445,Z1210,Z1210⟩,⟨Z1947,Z6586,Z1947,Z1947⟩,⟨Z2796,(R (R Z7404 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z512,(R (R Z4851 u39 39) u103 103),Z512,Z512⟩,⟨Z1359,(R (R Z5631 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2197,Z6812,Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R (R Z7472 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z747 u16 16),Z5023,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨Z2329,(R (R Z6940 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3273,(R Z7617 u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z7754,Z139⟩,⟨Z1139,Z5212,Z1139,Z1139⟩,⟨Z1828,Z6358,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7266,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4738,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1236,(R (R Z5482 u39 39) u103 103),Z1236,Z1236⟩,⟨Z1973,Z6715,Z1973,Z1973⟩,⟨(R Z2839 u103 103),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z547,(R (R Z4907 u14 14) u78 78),Z547,Z547⟩,⟨Z1396,(R (R Z5686 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2232,Z6833,Z2232,Z2232⟩,⟨(R u124 Z3029 124),Z7490,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5064 u14 14) u78 78),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1565 29),Z6066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R Z7026 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,(R Z7651 u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7676,(R u65 Z25 65)⟩,⟨(R u20 Z997 20),(R (R Z5109 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1629 u16 16),(R Z6166 u128 128),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2491 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3741,Z7785,Z194⟩,⟨Z1178,(R (R Z5260 u39 39) u103 103),Z1178,Z1178⟩,⟨Z1856,(R Z6446 u128 128),Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z7314,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4770,Z391,Z391⟩,⟨(R u93 Z1293 93),Z5550,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z6771,Z2069,Z2069⟩,⟨Z2859,(R (R Z7444 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z579,(R (R Z4958 u39 39) u103 103),Z579,Z579⟩,⟨(R u20 Z1427 20),Z5760,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2274 124),(R Z6862 u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3098 124),Z7537,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7706,(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1735 u33 33),Z6242,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2531 49),Z7210,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3811,Z7821,Z285⟩,⟨Z1198,(R (R Z5423 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z6518,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z7356,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),Z4822,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5604,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6793,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u128 128),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4996,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),Z5954,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6905,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z7576,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,Z7739,(R u1 Z103 1)⟩,⟨Z1121,(R (R Z5164 u14 14) u78 78),Z1121,Z1121⟩,⟨(R Z1815 u97 97),(R (R Z6310 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2579 49),Z7241,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R u20 Z1214 20),Z5459,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1953,Z6606,Z1953,Z1953⟩,⟨(R Z2813 u39 39),(R (R Z7408 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z522,Z4863,Z522,Z522⟩,⟨Z1376,Z5654,Z1376,Z1376⟩,⟨Z2209,Z6819,Z2209,Z2209⟩,⟨(R u124 Z2987 124),(R (R Z7477 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5031 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),Z6022,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6948,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3319,Z7634,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3663,Z7759,(R u20 Z160 20)⟩,⟨Z1144,Z5218,Z1144,Z1144⟩,⟨Z1832,Z6378,Z1832,Z1832⟩,⟨Z2628,(R Z7282 u128 128),Z2628,Z2628⟩⟩,⟨⟨Z357,(R (R Z4743 u39 39) u103 103),Z357,Z357⟩,⟨Z1243,Z5499,Z1243,Z1243⟩,⟨Z2030,(R (R Z6733 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2843,(R (R Z7426 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z555,(R (R Z4911 u14 14) u78 78),Z555,Z555⟩,⟨Z1406,Z5708,Z1406,Z1406⟩,⟨Z2238,Z6842,Z2238,Z2238⟩,⟨(R u124 Z3033 124),Z7501,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5072 u14 14) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1569 29),Z6086,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2452,(R (R Z7069 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3378,Z7655,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3467,(R Z7684 u128 128),(R u1 Z37 1)⟩,⟨(R u20 Z1001 20),(R (R Z5116 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1637,Z6182,Z1637,Z1637⟩,⟨(R u113 Z2507 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7793 u128 128),(R u65 Z227 65)⟩,⟨Z1182,(R (R Z5269 u39 39) u103 103),Z1182,Z1182⟩,⟨Z1860,Z6462,Z1860,Z1860⟩,⟨Z2750,Z7326,Z2750,Z2750⟩⟩,⟨⟨(R Z400 u80 80),Z4780,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,(R (R Z5562 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2073,(R (R Z6780 u16 16) u80 80),Z2073,Z2073⟩,⟨Z2869,(R (R Z7448 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4971 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1445,Z5774,Z1445,Z1445⟩,⟨(R u124 Z2278 124),Z6867,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3102 124),Z7548,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7714,(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1761 u97 97),Z6258,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2550 113),Z7218,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3821,(R Z7829 u128 128),(R Z294 u78 78)⟩,⟨(R u20 Z1202 20),Z5432,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1925,Z6542,Z1925,Z1925⟩,⟨(R u126 Z2777 126),Z7386,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z488,(R (R Z4830 u39 39) u103 103),Z488,Z488⟩,⟨Z1351,Z5612,Z1351,Z1351⟩,⟨(R u42 Z2150 42),Z6800,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2921 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z616 u80 80),Z5006,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R Z6916 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3235,Z7582,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7746,(R u65 Z117 65)⟩,⟨Z1128,(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),Z1128,Z1128⟩,⟨Z1820,(R (R Z6326 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z7250,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u20 Z1218 20),Z5467,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1962,Z6646,Z1962,Z1962⟩,⟨Z2820,(R (R Z7412 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z536,Z4875,Z536,Z536⟩,⟨Z1383,(R (R Z5664 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2218,Z6823,Z2218,Z2218⟩,⟨Z3012,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z883,Z5047,Z883,Z883⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6038,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2385 45),Z6974,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,Z7639,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z174,Z3689,Z7770,Z174⟩,⟨Z1148,(R (R Z5227 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1836,Z6390,Z1836,Z1836⟩,⟨Z2660,(R (R Z7297 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z365,(R (R Z4751 u14 14) u78 78),Z365,Z365⟩,⟨(R Z1250 u84 84),Z5521,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2044,Z6753,Z2044,Z2044⟩,⟨Z2847,(R (R Z7430 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z560,(R (R Z4917 u14 14) u78 78),Z560,Z560⟩,⟨Z1410,(R (R Z5717 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2242,(R Z6847 u128 128),Z2242,Z2242⟩,⟨Z3044,Z7515,Z3044,Z3044⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5091 u14 14) u78 78),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2459 u16 16),(R (R Z7078 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3390,Z7660,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z7667,(R u1 Z8 1)⟩,⟨(R u20 Z990 20),(R (R Z5101 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1594 93),Z6134,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u128 128),Z7089,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z185,Z3719,Z7777,Z185⟩,⟨Z1169,Z5246,Z1169,Z1169⟩,⟨Z1849,Z6410,Z1849,Z1849⟩,⟨(R Z2677 u84 84),(R (R Z7303 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4757 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1255 29),Z5528,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z6758,Z2050,Z2050⟩,⟨Z2852,(R (R Z7436 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u20 Z1415 20),(R (R Z5731 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2251,Z6852,Z2251,Z2251⟩,⟨(R u124 Z3082 124),Z7524,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7693,(R u1 Z42 1)⟩,⟨(R u20 Z1006 20),(R (R Z5122 u14 14) u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6206,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7199 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z263,Z3767,Z7806,Z263⟩,⟨Z1191,(R (R Z5286 u39 39) u103 103),Z1191,Z1191⟩,⟨Z1865,Z6486,Z1865,Z1865⟩,⟨Z2763,Z7341,Z2763,Z2763⟩⟩,⟨⟨(R Z405 u80 80),Z4803,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1328,(R (R Z5590 u39 39) u103 103),Z1328,Z1328⟩,⟨(R Z2078 u103 103),(R (R Z6785 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2878,(R (R Z7453 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z595,(R (R Z4983 u39 39) u103 103),Z595,Z595⟩,⟨(R u124 Z1455 124),(R (R Z5823 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2290 u106 106),Z6872,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u126 Z3202 126),(R Z7556 u128 128),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7731 u128 128),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z5151 u14 14) u78 78),Z1108,Z1108⟩,⟨(R (R Z1787 u33 33) u39 39),Z6286,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2555 113),Z7232,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3830,(R Z7847 u128 128),(R Z299 u78 78)⟩,⟨(R u20 Z1207 20),Z5438,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,⟨Z2787,(R (R Z7401 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u106 106),Z4840,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1356,(R (R Z5626 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u42 Z2158 42),Z6808,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z2942 u125 125),(R (R Z7469 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5017,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5990,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7604 u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7751,(R u65 Z128 65)⟩,⟨Z1136,Z5208,Z1136,Z1136⟩,⟨Z1825,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z7259,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4733 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1230,Z5476,Z1230,Z1230⟩,⟨Z1969,(R Z6706 u128 128),Z1969,Z1969⟩,⟨(R Z2836 u103 103),(R (R Z7417 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z544,Z4900,Z544,Z544⟩,⟨Z1392,Z5676,Z1392,Z1392⟩,⟨Z2225,Z6830,Z2225,Z2225⟩,⟨Z3025,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3025,Z3025⟩⟩,⟨⟨Z927,(R (R Z5061 u14 14) u78 78),Z927,Z927⟩,⟨(R u29 Z1556 29),Z6054,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z7013,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,Z7646,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R Z7672 u128 128),(R u65 Z20 65)⟩,⟨(R u20 Z994 20),(R (R Z5105 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1624,Z6154,Z1624,Z1624⟩,⟨(R (R Z2486 u80 80) u128 128),Z7180,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3730,Z7782,(R Z191 u84 84)⟩,⟨Z1173,(R (R Z5250 u39 39) u103 103),Z1173,Z1173⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7307,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,(R (R Z4764 u14 14) u78 78),Z385,Z385⟩,⟨(R u93 Z1286 93),Z5541,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2056,Z6766,Z2056,Z2056⟩,⟨Z2856,(R (R Z7440 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z573,Z4936,Z573,Z573⟩,⟨(R u20 Z1421 20),(R (R Z5753 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2260,Z6857,Z2260,Z2260⟩,⟨(R u124 Z3092 124),(R Z7530 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z7698,(R u65 Z62 65)⟩,⟨(R u20 Z1015 20),(R (R Z5129 u14 14) u78 78),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u42 Z1729 42),(R Z6231 u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2526 49),Z7204,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3794,(R Z7814 u128 128),Z276⟩,⟨Z1195,Z5302,Z1195,Z1195⟩,⟨Z1869,Z6502,Z1869,Z1869⟩,⟨Z2770,Z7346,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4815,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z5599,Z1342,Z1342⟩,⟨Z2082,(R (R Z6790 u16 16) u80 80),Z2082,Z2082⟩,⟨(R Z2887 u128 128),(R (R Z7457 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z605,Z4992,Z605,Z605⟩,⟨(R u29 Z1470 29),(R (R Z5834 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6901,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7570,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z7736,(R u1 Z99 1)⟩,⟨Z1117,(R (R Z5159 u14 14) u78 78),Z1117,Z1117⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6298 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2575,Z7238,Z2575,Z2575⟩⟩,⟨⟨Z308,Z3857,Z308,Z308⟩,⟨Z1211,(R (R Z5446 u39 39) u103 103),Z1211,Z1211⟩,⟨Z1948,Z6594,Z1948,Z1948⟩,⟨(R Z2810 u39 39),(R (R Z7405 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z513,Z4855,Z513,Z513⟩,⟨Z1360,Z5643,Z1360,Z1360⟩,⟨Z2198,Z6816,Z2198,Z2198⟩,⟨(R u126 Z2979 126),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z748 u16 16),Z5025,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z6006,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z6942 u16 16) u80 80),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3274,Z7621,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z7755,Z141⟩,⟨Z1140,Z5213,Z1140,Z1140⟩,⟨Z1829,Z6362,Z1829,Z1829⟩,⟨(R u113 Z2616 113),(R Z7271 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z4740,Z353,Z353⟩,⟨Z1237,(R (R Z5483 u39 39) u103 103),Z1237,Z1237⟩,⟨Z1974,(R (R Z6716 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2840,(R (R Z7423 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z548,(R (R Z4908 u14 14) u78 78),Z548,Z548⟩,⟨Z1400,Z5694,Z1400,Z1400⟩,⟨Z2235,Z6839,Z2235,Z2235⟩,⟨(R u124 Z3030 124),Z7494,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1566 29),Z6070,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z7039,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3372,Z7652,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7677 u128 128),(R u65 Z28 65)⟩,⟨(R u20 Z998 20),(R (R Z5111 u14 14) u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1630 u16 16),Z6170,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2495 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R Z7786 u128 128),(R u1 Z195 1)⟩,⟨Z1179,Z5262,Z1179,Z1179⟩,⟨Z1857,Z6450,Z1857,Z1857⟩,⟨(R u113 Z2726 113),Z7318,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z4772,Z392,Z392⟩,⟨(R u93 Z1299 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z6772,Z2070,Z2070⟩,⟨Z2860,(R (R Z7445 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z580,Z4968,Z580,Z580⟩,⟨(R u20 Z1430 20),(R (R Z5762 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2275,Z6863,Z2275,Z2275⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7538 u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,Z7708,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z6246,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z7212,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z286,Z3813,(R Z7822 u128 128),Z286⟩,⟨Z1199,Z5425,Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z6526,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2774 126),Z7362,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z455,Z4825,Z455,Z455⟩,⟨Z1348,Z5608,Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6794,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2891 u128 128),(R (R Z7461 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z5001,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6906,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3216,Z7578,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R Z7740 u128 128),(R u1 Z104 1)⟩,⟨Z1122,(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),Z1122,Z1122⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6314 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),Z7242,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨Z1215,Z5460,Z1215,Z1215⟩,⟨Z1954,Z6614,Z1954,Z1954⟩,⟨Z2815,(R (R Z7409 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z524,Z4864,Z524,Z524⟩,⟨Z1380,(R (R Z5655 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2210,Z6820,Z2210,Z2210⟩,⟨(R u126 Z2990 126),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5032 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6026 u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6953,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3320,Z7635,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3672,(R Z7762 u128 128),(R u20 Z161 20)⟩,⟨Z1145,Z5221,Z1145,Z1145⟩,⟨Z1833,Z6385,Z1833,Z1833⟩,⟨(R u20 Z2647 20),(R (R Z7293 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z359,Z4745,Z359,Z359⟩,⟨Z1247,Z5505,Z1247,Z1247⟩,⟨Z2041,(R (R Z6749 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2844,(R (R Z7427 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z556,(R (R Z4912 u14 14) u78 78),Z556,Z556⟩,⟨Z1407,(R (R Z5709 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2239,Z6844,Z2239,Z2239⟩,⟨(R u124 Z3034 124),Z7505,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5088 u14 14) u78 78),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1580 93),Z6094,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2456,(R (R Z7070 u16 16) u80 80),Z2456,Z2456⟩,⟨Z3382,Z7656,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3495,Z7688,(R u1 Z38 1)⟩,⟨(R u20 Z1002 20),(R (R Z5117 u14 14) u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1653 u80 80),Z6186,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7797,(R u65 Z232 65)⟩,⟨Z1183,Z5271,Z1183,Z1183⟩,⟨Z1861,Z6466,Z1861,Z1861⟩,⟨Z2757,Z7334,Z2757,Z2757⟩⟩,⟨⟨(R Z401 u80 80),Z4783,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1321,(R (R Z5565 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2074,(R (R Z6781 u16 16) u80 80),Z2074,Z2074⟩,⟨Z2870,(R (R Z7449 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z590 u16 16),Z4975,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1446 124),(R (R Z5790 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2285 124),(R Z6868 u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7550,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,Z7716,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6266,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2551 113),(R Z7226 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3823,Z7833,(R Z295 u78 78)⟩,⟨Z1203,Z5433,Z1203,Z1203⟩,⟨Z1930,Z6546,Z1930,Z1930⟩,⟨(R u126 Z2778 126),(R Z7387 u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z499,Z4834,Z499,Z499⟩,⟨Z1352,Z5613,Z1352,Z1352⟩,⟨(R u42 Z2151 42),Z6804,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2927 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z617 u80 80),Z5008,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1489 93),Z5974,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,(R Z7587 u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7747 u128 128),(R u65 Z118 65)⟩,⟨Z1132,(R (R Z5179 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1821,(R (R Z6330 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7251,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3883,Z340,Z340⟩,⟨(R u20 Z1219 20),Z5468,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1963,Z6658,Z1963,Z1963⟩,⟨Z2822,(R (R Z7413 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z539,(R (R Z4877 u39 39) u103 103),Z539,Z539⟩,⟨Z1386,Z5666,Z1386,Z1386⟩,⟨Z2219,Z6825,Z2219,Z2219⟩,⟨Z3016,(R (R Z7483 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u20 Z894 20),Z5053,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6042 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2386 45),Z6976,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,Z7641,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z176,Z3690,Z7773,Z176⟩,⟨Z1154,Z5234,Z1154,Z1154⟩,⟨Z1837,Z6394,Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z366,(R (R Z4753 u14 14) u78 78),Z366,Z366⟩,⟨Z1251,Z5522,Z1251,Z1251⟩,⟨Z2045,Z6754,Z2045,Z2045⟩,⟨Z2848,(R (R Z7432 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z561,(R (R Z4920 u14 14) u78 78),Z561,Z561⟩,⟨Z1411,Z5720,Z1411,Z1411⟩,⟨(R u42 Z2243 42),Z6848,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3045,Z7516,Z3045,Z3045⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5093 u14 14) u78 78),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z6114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2460 u16 16),(R (R Z7080 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3393,Z7661,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7668,(R u1 Z12 1)⟩,⟨(R u20 Z991 20),(R (R Z5102 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1595 93),Z6138,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2483 u80 80),Z7092,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z188 u84 84),Z3722,Z7778,(R Z188 u84 84)⟩,⟨Z1170,Z5247,Z1170,Z1170⟩,⟨Z1850,Z6414,Z1850,Z1850⟩,⟨Z2681,(R (R Z7304 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4758 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1260 29),Z5531,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2052 u39 39),(R Z6763 u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2853,(R (R Z7437 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z567,Z4928,Z567,Z567⟩,⟨Z1416,Z5739,Z1416,Z1416⟩,⟨(R u42 Z2253 42),Z6854,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 Z3086 124),Z7525,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,Z7695,(R u1 Z43 1)⟩,⟨(R u20 Z1007 20),(R (R Z5123 u14 14) u78 78),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6210,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3773,(R Z7807 u128 128),(R Z269 u14 14)⟩,⟨Z1192,(R (R Z5288 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1866,(R Z6490 u128 128),Z1866,Z1866⟩,⟨Z2764,(R Z7342 u128 128),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R Z4805 u39 39) u103 103),Z406,Z406⟩,⟨Z1329,Z5592,Z1329,Z1329⟩,⟨(R Z2079 u103 103),(R (R Z6786 u16 16) u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2879,(R (R Z7454 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z599,Z4985,Z599,Z599⟩,⟨(R u124 Z1458 124),(R (R Z5824 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2297 45),(R Z6873 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3203 126),Z7558,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,Z7733,(R u1 Z90 1)⟩,⟨Z1111,(R (R Z5153 u14 14) u78 78),Z1111,Z1111⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6290 u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2556 113),Z7234,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3852,Z300,Z300⟩,⟨(R u20 Z1208 20),Z5439,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1940,Z6574,Z1940,Z1940⟩,⟨Z2789,(R (R Z7402 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4841 u39 39) u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1357,(R (R Z5627 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u42 Z2159 42),Z6810,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2946,(R (R Z7470 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z724,Z5020,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5994,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3263 u125 125),Z7606,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7752,(R u65 Z129 65)⟩,⟨Z1137,Z5209,Z1137,Z1137⟩,⟨Z1826,Z6350,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z7260,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4734,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1231,Z5477,Z1231,Z1231⟩,⟨Z1971,(R Z6710 u128 128),Z1971,Z1971⟩,⟨(R Z2837 u103 103),(R (R Z7419 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z545,(R (R Z4904 u14 14) u78 78),Z545,Z545⟩,⟨Z1394,(R (R Z5681 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2229,Z6831,Z2229,Z2229⟩,⟨(R u124 Z3026 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5062 u14 14) u78 78),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1557 29),Z6058,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R Z7015 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,Z7647,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7673,(R u65 Z21 65)⟩,⟨(R u20 Z995 20),(R (R Z5106 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1627 u16 16),Z6158,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7182,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3733,Z7783,(R Z192 u84 84)⟩,⟨Z1175,Z5254,Z1175,Z1175⟩,⟨Z1854,Z6434,Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z7311,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,(R (R Z4767 u14 14) u78 78),Z386,Z386⟩,⟨(R u93 Z1287 93),Z5542,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6769,Z2067,Z2067⟩,⟨Z2857,(R (R Z7442 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z574,Z4952,Z574,Z574⟩,⟨(R u20 Z1424 20),Z5755,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2267 u60 60),Z6860,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3093 124),Z7532,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7699,(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u42 Z1730 42),(R (R Z6234 u16 16) u80 80),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2528 49),Z7206,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3795,Z7818,Z277⟩,⟨Z1196,Z5309,Z1196,Z1196⟩,⟨Z1870,Z6506,Z1870,Z1870⟩,⟨(R u126 Z2771 126),Z7353,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4818 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5600 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6791 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R Z2888 u128 128),(R (R Z7458 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z606,Z4993,Z606,Z606⟩,⟨(R u29 Z1474 29),Z5853,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7571,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7737,(R u1 Z101 1)⟩,⟨Z1118,(R (R Z5160 u14 14) u78 78),Z1118,Z1118⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6302 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z7239,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3861,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u20 Z1212 20),Z5455,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1950,(R Z6598 u128 128),Z1950,Z1950⟩,⟨(R Z2811 u39 39),(R (R Z7406 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z518,Z4859,Z518,Z518⟩,⟨Z1368,Z5649,Z1368,Z1368⟩,⟨Z2199,(R Z6817 u128 128),Z2199,Z2199⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7474 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z767,Z5028,Z767,Z767⟩,⟨(R u29 Z1502 29),Z6014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3284,(R Z7622 u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3649,Z7757,(R u20 Z158 20)⟩,⟨Z1142,(R (R Z5214 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1830,Z6366,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z7272,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z4741,Z354,Z354⟩,⟨Z1241,(R (R Z5484 u39 39) u103 103),Z1241,Z1241⟩,⟨Z1975,Z6720,Z1975,Z1975⟩,⟨Z2841,(R (R Z7424 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z550,(R (R Z4909 u14 14) u78 78),Z550,Z550⟩,⟨Z1402,Z5697,Z1402,Z1402⟩,⟨Z2236,Z6840,Z2236,Z2236⟩,⟨(R u124 Z3031 124),Z7495,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5067 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1567 29),Z6074,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z7054,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,Z7653,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3464,Z7678,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z999 20),(R (R Z5114 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1631 u16 16),(R (R Z6174 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7192 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,Z7787,(R u1 Z206 1)⟩,⟨Z1180,Z5264,Z1180,Z1180⟩,⟨Z1858,Z6454,Z1858,Z1858⟩,⟨(R Z2731 u125 125),Z7321,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z395,Z4773,Z395,Z395⟩,⟨(R Z1304 u81 81),Z5555,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2071,Z6773,Z2071,Z2071⟩,⟨Z2864,(R (R Z7446 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z581,Z4969,Z581,Z581⟩,⟨Z1442,(R (R Z5764 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u124 Z2276 124),Z6864,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7546,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7711 u128 128),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6250,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2548,Z7213,Z2548,Z2548⟩⟩,⟨⟨Z289,Z3816,Z7823,Z289⟩,⟨Z1200,Z5427,Z1200,Z1200⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6530 u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u126 Z2775 126),Z7364,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨Z1349,(R (R Z5609 u39 39) u103 103),Z1349,Z1349⟩,⟨(R (R Z2133 u97 97) u106 106),Z6795,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z2892 u128 128),(R (R Z7462 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z614 u80 80),Z5003,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),Z5962,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6909,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3232,Z7580,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7741,(R u65 Z115 65)⟩,⟨Z1125,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),Z1125,Z1125⟩,⟨Z1818,(R (R Z6318 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z7248,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨Z1216,Z5463,Z1216,Z1216⟩,⟨Z1957,Z6630,Z1957,Z1957⟩,⟨Z2817,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z525,(R (R Z4868 u39 39) u103 103),Z525,Z525⟩,⟨Z1381,Z5657,Z1381,Z1381⟩,⟨Z2212,Z6821,Z2212,Z2212⟩,⟨Z2999,(R (R Z7479 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5035 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6030,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2382,(R Z6970 u128 128),Z2382,Z2382⟩,⟨Z3321,Z7636,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,Z3675,(R Z7765 u128 128),Z163⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨Z1834,Z6386,Z1834,Z1834⟩,⟨(R Z2649 u60 60),(R (R Z7295 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z360,Z4747,Z360,Z360⟩,⟨(R Z1248 u84 84),Z5511,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2042,Z6750,Z2042,Z2042⟩,⟨Z2845,(R (R Z7428 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z557,(R (R (R (R Z4913 u14 14) u39 39) u78 78) u103 103),Z557,Z557⟩,⟨Z1408,Z5713,Z1408,Z1408⟩,⟨Z2240,Z6845,Z2240,Z2240⟩,⟨(R u124 Z3035 124),Z7506,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z979,(R (R Z5089 u14 14) u78 78),Z979,Z979⟩,⟨(R u93 Z1581 93),(R Z6098 u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),(R (R Z7074 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3384,Z7658,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3500,Z7689,(R u1 Z39 1)⟩,⟨(R u20 Z1003 20),(R (R Z5118 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1654 u128 128),Z6190,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7802 u128 128),(R u65 Z233 65)⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z1862,Z6470,Z1862,Z1862⟩,⟨(R Z2758 u62 62),Z7335,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z402,Z4799,Z402,Z402⟩,⟨Z1322,Z5573,Z1322,Z1322⟩,⟨Z2075,(R (R Z6782 u16 16) u80 80),Z2075,Z2075⟩,⟨Z2872,(R (R Z7450 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z591 u16 16),Z4979,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1449 124),(R (R Z5792 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2286,Z6869,Z2286,Z2286⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7551 u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R Z7717 u128 128),(R u65 Z71 65)⟩,⟨(R Z1091 u81 81),(R (R Z5147 u14 14) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6270,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2552 113),Z7228,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z3825,(R Z7836 u128 128),Z296⟩,⟨Z1204,Z5434,Z1204,Z1204⟩,⟨Z1931,Z6554,Z1931,Z1931⟩,⟨Z2779,(R (R Z7398 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z506 u78 78),Z4837,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,(R (R Z5617 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u42 Z2152 42),(R Z6805 u128 128),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2928 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5011,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5978,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7590,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7748,(R u65 Z125 65)⟩,⟨Z1133,(R (R Z5182 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1822,(R (R Z6334 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z7255,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨(R u20 Z1220 20),Z5472,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1966,Z6666,Z1966,Z1966⟩,⟨Z2828,(R (R Z7414 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z541,(R (R Z4878 u39 39) u103 103),Z541,Z541⟩,⟨Z1388,Z5671,Z1388,Z1388⟩,⟨Z2220,Z6827,Z2220,Z2220⟩,⟨Z3018,(R (R Z7484 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z902,(R (R Z5058 u14 14) u78 78),Z902,Z902⟩,⟨Z1553,Z6045,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6984,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7643,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z178,Z3691,Z7774,Z178⟩,⟨Z1155,Z5235,Z1155,Z1155⟩,⟨Z1838,(R Z6398 u128 128),Z1838,Z1838⟩,⟨(R u124 Z2665 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z369,(R (R Z4754 u14 14) u78 78),Z369,Z369⟩,⟨(R Z1252 u84 84),Z5523,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2047,Z6755,Z2047,Z2047⟩,⟨Z2849,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2849,Z2849⟩⟩,⟨⟨Z562,Z4922,Z562,Z562⟩,⟨Z1412,Z5721,Z1412,Z1412⟩,⟨(R u42 Z2244 42),Z6849,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3051,Z7519,Z3051,Z3051⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z6118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2461 u16 16),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3394,Z7662,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3430,Z7669,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z992 20),(R (R Z5103 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1604,Z6142,Z1604,Z1604⟩,⟨(R (R Z2484 u80 80) u128 128),Z7107,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z189,Z3724,Z7780,Z189⟩,⟨Z1171,Z5248,Z1171,Z1171⟩,⟨Z1851,Z6418,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4759 u14 14) u78 78),Z380,Z380⟩,⟨(R u29 Z1261 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2053 u39 39),(R (R Z6764 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2854,(R (R Z7438 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z568,(R (R Z4929 u39 39) u103 103),Z568,Z568⟩,⟨(R u20 Z1418 20),Z5742,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u42 Z2255 42),(R Z6855 u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 Z3087 124),Z7526,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R Z7696 u128 128),(R u1 Z44 1)⟩,⟨(R u20 Z1008 20),(R (R Z5126 u14 14) u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3783,Z7808,Z270⟩,⟨Z1193,(R (R Z5291 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1867,Z6494,Z1867,Z1867⟩,⟨(R u126 Z2768 126),Z7344,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4809,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5594,Z1335,Z1335⟩,⟨(R Z2080 u103 103),(R (R Z6787 u16 16) u80 80),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2882,(R (R Z7455 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z600,Z4990,Z600,Z600⟩,⟨(R Z1460 u84 84),(R (R Z5827 u39 39) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2298 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7567,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z7734,(R u1 Z91 1)⟩,⟨Z1114,(R (R Z5156 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1789 u33 33),(R (R Z6294 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2557 113),Z7236,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3854,Z302,Z302⟩,⟨Z1209,Z5442,Z1209,Z1209⟩,⟨Z1943,Z6578,Z1943,Z1943⟩,⟨Z2792,(R (R Z7403 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4845,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1358,(R (R Z5628 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7471 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5021 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5998,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6939 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3272,Z7612,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7753 u128 128),(R u65 Z130 65)⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨Z1827,Z6354,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z7261,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4737,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1235,Z5480,Z1235,Z1235⟩,⟨Z1972,Z6714,Z1972,Z1972⟩,⟨(R Z2838 u103 103),(R (R Z7421 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z546,(R (R Z4906 u14 14) u78 78),Z546,Z546⟩,⟨Z1395,(R (R Z5683 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2231,Z6832,Z2231,Z2231⟩,⟨(R u124 Z3028 124),Z7489,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5063 u14 14) u78 78),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1564 29),Z6062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R Z7021 u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,Z7648,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7674,(R u65 Z24 65)⟩,⟨(R u20 Z996 20),(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1628,Z6162,Z1628,Z1628⟩,⟨(R u49 Z2490 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3735,Z7784,(R Z193 u84 84)⟩,⟨Z1177,Z5257,Z1177,Z1177⟩,⟨Z1855,Z6442,Z1855,Z1855⟩,⟨(R u113 Z2719 113),Z7313,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4769,Z389,Z389⟩,⟨(R u93 Z1292 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z6770,Z2068,Z2068⟩,⟨Z2858,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2858,Z2858⟩⟩,⟨⟨Z575,Z4957,Z575,Z575⟩,⟨Z1425,Z5757,Z1425,Z1425⟩,⟨Z2273,Z6861,Z2273,Z2273⟩,⟨(R u124 Z3094 124),Z7533,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,Z7705,(R u65 Z64 65)⟩,⟨(R u29 Z1050 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u42 Z1732 42),Z6238,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u49 Z2530 49),Z7208,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3799,Z7819,Z283⟩,⟨Z1197,Z5420,Z1197,Z1197⟩,⟨(R (R Z1894 u33 33) u39 39),Z6510,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2772,Z7354,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),Z4821,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,Z5603,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,(R (R Z7459 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z611,(R (R Z4994 u39 39) u103 103),Z611,Z611⟩,⟨(R u29 Z1477 29),Z5856,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6903,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7572,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7738,(R u1 Z102 1)⟩,⟨Z1119,(R (R Z5161 u14 14) u78 78),Z1119,Z1119⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6306 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z7240,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3866,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1213 20),(R (R Z5456 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1951,Z6602,Z1951,Z1951⟩,⟨(R Z2812 u39 39),(R (R Z7407 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z519,(R (R Z4860 u39 39) u103 103),Z519,Z519⟩,⟨Z1370,Z5653,Z1370,Z1370⟩,⟨Z2205,Z6818,Z2205,Z2205⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7475 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5030 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),Z6018,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z7633,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3651,(R Z7758 u128 128),Z159⟩,⟨Z1143,Z5216,Z1143,Z1143⟩,⟨Z1831,Z6374,Z1831,Z1831⟩,⟨Z2626,(R Z7277 u128 128),Z2626,Z2626⟩⟩,⟨⟨Z356,Z4742,Z356,Z356⟩,⟨Z1242,(R (R Z5487 u39 39) u103 103),Z1242,Z1242⟩,⟨Z1976,Z6724,Z1976,Z1976⟩,⟨Z2842,(R (R Z7425 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z551,(R (R Z4910 u14 14) u78 78),Z551,Z551⟩,⟨Z1403,Z5704,Z1403,Z1403⟩,⟨Z2237,Z6841,Z2237,Z2237⟩,⟨(R u124 Z3032 124),(R Z7500 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z936,(R (R Z5069 u14 14) u78 78),Z936,Z936⟩,⟨(R u29 Z1568 29),Z6078,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R (R Z7068 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R Z7681 u128 128),(R u1 Z36 1)⟩,⟨(R u20 Z1000 20),(R (R Z5115 u14 14) u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1632 u16 16),Z6178,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2506 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z7790 u128 128),(R u65 Z221 65)⟩,⟨Z1181,Z5268,Z1181,Z1181⟩,⟨Z1859,Z6458,Z1859,Z1859⟩,⟨Z2734,Z7323,Z2734,Z2734⟩⟩,⟨⟨Z398,(R (R Z4776 u39 39) u103 103),Z398,Z398⟩,⟨Z1307,(R (R Z5560 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2072,(R (R Z6779 u16 16) u80 80),Z2072,Z2072⟩,⟨Z2867,(R (R Z7447 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z585,Z4970,Z585,Z585⟩,⟨(R u124 Z1443 124),(R (R Z5767 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2277,Z6865,Z2277,Z2277⟩,⟨(R (R u124 Z3101 124) u128 128),Z7547,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,Z7712,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6254,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2549 113),(R Z7214 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3818,(R Z7826 u128 128),Z292⟩,⟨Z1201,Z5431,Z1201,Z1201⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨Z2776,Z7371,Z2776,Z2776⟩⟩,⟨⟨(R u42 Z475 42),Z4829,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1350,Z5611,Z1350,Z1350⟩,⟨(R u42 Z2139 42),Z6799,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u49 Z2895 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z615,(R (R Z5004 u39 39) u103 103),Z615,Z615⟩,⟨(R u93 Z1486 93),Z5966,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6910,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3234,Z7581,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7742,(R u65 Z116 65)⟩,⟨Z1127,(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),Z1127,Z1127⟩,⟨Z1819,(R (R Z6322 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z7249,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1217,(R (R Z5465 u39 39) u103 103),Z1217,Z1217⟩,⟨Z1960,Z6638,Z1960,Z1960⟩,⟨Z2818,(R (R Z7411 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z531,Z4872,Z531,Z531⟩,⟨Z1382,Z5662,Z1382,Z1382⟩,⟨Z2217,Z6822,Z2217,Z2217⟩,⟨Z3011,(R (R Z7481 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z776,Z5046,Z776,Z776⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6971,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z7637,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z172,Z3679,Z7769,Z172⟩,⟨Z1147,Z5225,Z1147,Z1147⟩,⟨Z1835,Z6387,Z1835,Z1835⟩,⟨(R u124 Z2659 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z363,Z4750,Z363,Z363⟩,⟨(R Z1249 u84 84),(R (R Z5513 u39 39) u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2043,Z6752,Z2043,Z2043⟩,⟨Z2846,(R (R Z7429 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z559,(R (R Z4915 u14 14) u78 78),Z559,Z559⟩,⟨Z1409,Z5716,Z1409,Z1409⟩,⟨Z2241,Z6846,Z2241,Z2241⟩,⟨Z3041,Z7512,Z3041,Z3041⟩⟩,⟨⟨Z980,(R (R Z5090 u14 14) u78 78),Z980,Z980⟩,⟨(R u93 Z1582 93),Z6106,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2458 u16 16),(R (R Z7075 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3385,(R Z7659 u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3506,Z7690,(R u1 Z40 1)⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6194,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7803,(R u65 Z239 65)⟩,⟨Z1187,(R (R Z5277 u39 39) u103 103),Z1187,Z1187⟩,⟨Z1863,Z6478,Z1863,Z1863⟩,⟨(R Z2760 u62 62),Z7336,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4800,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1323,Z5583,Z1323,Z1323⟩,⟨Z2076,(R (R Z6783 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2873,(R (R Z7451 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z593,Z4980,Z593,Z593⟩,⟨Z1451,(R (R Z5795 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u124 Z2287 124),Z6870,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7553,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3578,Z7719,Z87⟩,⟨Z1095,(R (R Z5148 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z7229,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3826,(R Z7839 u128 128),(R Z297 u78 78)⟩,⟨Z1205,(R (R Z5435 u39 39) u103 103),Z1205,Z1205⟩,⟨Z1934,Z6562,Z1934,Z1934⟩,⟨(R u126 Z2780 126),(R (R Z7399 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4838,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1354,Z5621,Z1354,Z1354⟩,⟨(R u42 Z2156 42),Z6806,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2933 113),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5013 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5982,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7593,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7749,(R u65 Z126 65)⟩,⟨Z1134,(R (R Z5186 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1823,(R (R Z6338 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z7257,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z3885,Z347,Z347⟩,⟨Z1221,(R (R Z5473 u39 39) u103 103),Z1221,Z1221⟩,⟨Z1967,Z6690,Z1967,Z1967⟩,⟨Z2831,(R (R Z7415 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z542,(R (R Z4879 u39 39) u103 103),Z542,Z542⟩,⟨Z1389,(R (R Z5672 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2223,(R Z6828 u128 128),Z2223,Z2223⟩,⟨(R Z3020 u60 60),(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5059 u14 14) u78 78),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6986,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z7644,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z180,Z3708,(R Z7775 u128 128),Z180⟩,⟨Z1158,(R (R Z5239 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1847,Z6402,Z1847,Z1847⟩,⟨(R u124 Z2668 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z372,(R (R Z4755 u14 14) u78 78),Z372,Z372⟩,⟨(R Z1253 u84 84),(R (R Z5524 u39 39) u103 103),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2048,Z6756,Z2048,Z2048⟩,⟨Z2850,(R (R Z7434 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z563,Z4924,Z563,Z563⟩,⟨Z1413,(R (R Z5726 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u42 Z2246 42),Z6850,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3080 124),(R Z7521 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5096 u14 14) u78 78),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z6122,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2466,Z7085,Z2466,Z2466⟩,⟨Z3395,Z7663,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33327 ok33327)
