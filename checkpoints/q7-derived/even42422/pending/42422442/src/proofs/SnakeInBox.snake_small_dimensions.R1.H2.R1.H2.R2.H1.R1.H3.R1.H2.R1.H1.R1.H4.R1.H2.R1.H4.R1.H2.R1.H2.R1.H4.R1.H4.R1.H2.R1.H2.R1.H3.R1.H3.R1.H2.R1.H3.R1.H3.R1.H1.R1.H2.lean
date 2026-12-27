import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s23755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11544059948) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 1135023662652391508) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 135253889826864) (lf 61028197523471) (lf 61028197523471)) (lf 16577880275)) (node (node (lf 9740205138888510980100) (lf 105561169854480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93089501971846011145191444) (lf 1130512368053829652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15034138824) (lf 1139548161054572732)) (node (node (lf 3556941843) (lf 109962706092076) (lf 3556941843) (lf 3556941843)) (node (lf 1564851) (lf 138004682899566) (lf 1564851) (lf 1564851)) (lf 1925315) (lf 3260711)) (node (node (lf 1466531) (lf 1008906378532208694) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 9003056021156922195982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943819) (lf 3440987))) (node (node (node (lf 1335443) (lf 1135012670153392192) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 137999849668635) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 1062963874557165638) (lf 14430134419) (lf 14430134419)) (lf 139104664461525)) (node (node (lf 42332338626571) (lf 16912449552) (lf 42332338626571) (lf 42332338626571)) (node (lf 9002857885867424645268) (lf 1130537656955863062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1126021967398977738) (lf 3162371)) (node (node (lf 100615985488019) (lf 8264961095818015064110) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 936826796945555464) (lf 1581245) (lf 1581245)) (lf 15638241445) (lf 3424565)) (node (node (lf 56628540203047) (lf 112163071557696) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 747680004737122326) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091597) (lf 3228009))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 1130537656016338952) (lf 855780147877691534) (lf 855780147877691534)) (lf 16443482325) (lf 135805189939383)) (node (node (lf 43433863536651) (lf 819742001653530654) (lf 43433863536651) (lf 43433863536651)) (node (lf 100617327796375) (lf 138001863180336) (lf 100617327796375) (lf 100617327796375)) (lf 2072797) (lf 3490059)) (node (node (lf 153935386165268) (lf 1135002771931119662) (lf 153935386165268) (lf 153935386165268)) (node (lf 12953575599) (lf 1107999866670202888) (lf 12953575599) (lf 12953575599)) (lf 6912794663) (lf 3375425)) (node (node (lf 12416508069) (lf 116561655005256) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 9076843001849941131286) (lf 13490495625) (lf 13490495625)) (lf 132507192058031) (lf 3449251))) (node (node (node (lf 2617434119) (lf 11543085072) (lf 2617434119) (lf 2617434119)) (node (lf 11216124826914795126800) (lf 1130485979371716622) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14430134423) (lf 8121032761)) (node (node (lf 10035244958226898321416) (lf 116558836432926) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8120705081) (lf 1130512371275055172) (lf 8120705081) (lf 8120705081)) (lf 843877) (lf 3424537)) (node (node (lf 10671546511) (lf 105565196386356) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 936831195394785294) (lf 1663171) (lf 1663171)) (lf 13282196222757368004680) (lf 3391821)) (node (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1107976775717486630) (lf 130305886871749) (lf 130305886871749)) (lf 7584161841) (lf 123156241842192)))) (node (node (node (node (lf 1106053) (lf 11678277678) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 131955757547606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556937) (lf 1044949475108126776) (lf 123709085556937) (lf 123709085556937)) (lf 2007157)) (node (node (lf 1138699) (lf 13422362640) (lf 1138699) (lf 1138699)) (node (lf 134702591025331) (lf 1130538756333289492) (lf 134702591025331) (lf 134702591025331)) (lf 778323) (lf 8389599329)) (node (node (lf 12147925125) (lf 8855446056262632734764) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 1130534363923857512) (lf 2056371) (lf 2056371)) (lf 7315726437) (lf 3391789)) (node (node (lf 10773348923200854310916) (lf 963870383869182006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 936838892378947604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68726792478797) (lf 3318163))) (node (node (node (lf 872488965) (lf 109959216431139) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 1130481580922486792) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 9076861042636729712710) (lf 64327135158341) (lf 64327135158341)) (lf 1135041812513980596)) (node (node (lf 81000834017446539126980612) (lf 8264925058224903012382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 138002669273124) (lf 31339772698647) (lf 31339772698647)) (lf 8389402717) (lf 3293443)) (node (node (lf 118208171532423) (lf 8265006131814288850990) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 936838891573641224) (lf 16980091061) (lf 16980091061)) (lf 16443547845) (lf 3359031)) (node (node (lf 10847144912192639614982) (lf 116561118134336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 114359276011542) (lf 128106595147973) (lf 128106595147973)) (lf 139104127393965) (lf 3506539))) (node (node (node (lf 13221601413) (lf 16107462768) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 1130485979237498892) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16443416725) (lf 1112522164304265398)) (node (node (lf 96217938911371) (lf 864777997927317534) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076626847213796245654) (lf 138004547862576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6376054863) (lf 3162383)) (node (node (lf 221203) (lf 9298239972726016966702) (lf 221203) (lf 221203)) (node (lf 12819226783) (lf 936838891842076684) (lf 12819226783) (lf 12819226783)) (lf 15638257831) (lf 3506497)) (node (node (lf 15637880999) (lf 1080973869785677896) (lf 15637880999) (lf 15637880999)) (node (lf 8560226109437932765320) (lf 114360215535652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131957436268718) (lf 3391869))) (node (node (node (lf 10134560903) (lf 95665565057040) (lf 10134560903) (lf 10134560903)) (node (lf 7717969971) (lf 1130504671069667342) (lf 7717969971) (lf 7717969971)) (lf 16577650887) (lf 1007731)) (node (node (lf 1225005488064790536) (lf 123155906297886) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12953526453) (lf 1130534361507938372) (lf 12953526453) (lf 12953526453)) (lf 942187) (lf 3408159)) (node (node (lf 14966579343) (lf 9298167918430513791028) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943860034904130) (lf 828740400520232974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16175145191) (lf 3359055)) (node (node (lf 15772000427) (lf 14362001486) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 1107999868683468838) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919587536) (lf 774708756708950046)))) (node (node (node (node (lf 1597573) (lf 878307492667850806) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 1135030259722158176) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 936857587298123844) (lf 123159329734856) (lf 123159329734856)) (lf 68727597867061)) (node (node (lf 11476770955) (lf 116556286296080) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 1130504671606538262) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 8389402689)) (node (node (lf 1237015) (lf 11543707692) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1130537662727225452) (lf 4362575917) (lf 4362575917)) (lf 7852630117) (lf 3457327)) (node (node (lf 15369347237) (lf 131953610063926) (lf 15369347237) (lf 15369347237)) (node (lf 963880284776317062) (lf 936857584076898324) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104396091627) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1597518) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 137997836484616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 1108016364176457838) (lf 64327135043605) (lf 64327135043605)) (lf 1135041811574325428)) (node (node (lf 13758472325) (lf 95668115193886) (lf 13758472325) (lf 13758472325)) (node (lf 65424633159703) (lf 1130512369261789222) (lf 65424633159703) (lf 65424633159703)) (lf 15101305037) (lf 3547567)) (node (node (lf 963870386419851410) (lf 105564793733166) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 1098953083654111240) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 3277113)) (node (node (lf 15503581351) (lf 1080969471739166784) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 936849887629606934) (lf 114912455614601) (lf 114912455614601)) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 1105927) (lf 1597560) (lf 1105927) (lf 1105927)) (node (lf 35737416622097) (lf 1130511268005314572) (lf 35737416622097) (lf 35737416622097)) (lf 65426781003847) (lf 66528440393833)) (node (node (lf 95667109314694) (lf 112160789856286) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 1130511270958104632) (lf 35737953558581) (lf 35737953558581)) (lf 15101321375) (lf 3440913)) (node (node (lf 1810573) (lf 7084369478396991160372) (lf 1810573) (lf 1810573)) (node (lf 11806208975238779568176) (lf 9076626823570268815372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577781959) (lf 3195205)) (node (node (lf 15637717129) (lf 13422755912) (lf 15637717129) (lf 15637717129)) (node (lf 5167996939) (lf 1044949473765949476) (lf 5167996939) (lf 5167996939)) (lf 62129856946281) (lf 3383707))) (node (node (node (lf 11208351879) (lf 900818886352863248) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 1130531059349127182) (lf 12282388627) (lf 12282388627)) (lf 9076798001593970114710) (lf 2056427)) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 138002669551686) (lf 516147) (lf 516147)) (lf 1990885) (lf 3522847)) (node (node (lf 15101075615) (lf 138550545711156) (lf 15101075615) (lf 15101075615)) (node (lf 97926681115943859833552900) (lf 8560117990604973473806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16175145161) (lf 3391829)) (node (node (lf 1417261) (lf 983118) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1044936275599491120) (lf 121509793800333) (lf 121509793800333)) (lf 132507124957392) (lf 1080953531370700830)))) (node (node (node (node (lf 1597575) (lf 100066497855542) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 16107110512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1107999870696734788) (lf 5839167571) (lf 5839167571)) (lf 112434676557187077582389332)) (node (node (lf 13624500363) (lf 15033171984) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 138002669158422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056415) (lf 7584096321)) (node (node (lf 3691241495) (lf 7379517380278345973806) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 1130537662861443182) (lf 8389107757) (lf 8389107757)) (lf 6778560549) (lf 3244337)) (node (node (lf 125906229502117) (lf 8855337980866691924032) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9076843000750429503508) (lf 1646665) (lf 1646665)) (lf 139104127639725) (lf 3309923))) (node (node (node (lf 4630683653) (lf 123158389522528) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 138002669043720) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443416787) (lf 9076870070726705397868) (lf 16443416787) (lf 16443416787)) (lf 65428660084791)) (node (node (lf 17043571204107) (lf 98966650126366) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802505339063) (lf 1130534359494672422) (lf 135802505339063) (lf 135802505339063)) (lf 16980353237) (lf 3293449)) (node (node (lf 1543675913) (lf 112161863598126) (lf 1543675913) (lf 1543675913)) (node (lf 4228309039) (lf 936857583271591944) (lf 4228309039) (lf 4228309039)) (lf 7449927751) (lf 3440955)) (node (node (lf 100617059360903) (lf 12885884992) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399365) (lf 936857584211116054) (lf 14027399365) (lf 14027399365)) (lf 110620845065368920025317422) (lf 3252619))) (node (node (node (lf 4764803079) (lf 86869471903760) (lf 4764803079) (lf 4764803079)) (node (lf 62125695672337) (lf 1130534357749841932) (lf 62125695672337) (lf 62125695672337)) (lf 12618104419007622332438) (lf 66528440295481)) (node (node (lf 9346855575561) (lf 1134993975838097438) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 1130533261190987832) (lf 66524816023607) (lf 66524816023607)) (lf 1843423) (lf 3358995)) (node (node (lf 10551816850382935736334) (lf 7822284277342989189172) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 9076861010750892507148) (lf 581699) (lf 581699)) (lf 1908841) (lf 3293511)) (node (node (lf 127554490237064) (lf 116561923440716) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928551661581) (lf 1107999868549251108) (lf 59928551661581) (lf 59928551661581)) (lf 7584210993) (lf 94568939094032))) (node (node (node (lf 13356032135) (lf 900819985864507408) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1130485979774369812) (lf 1482805) (lf 1482805)) (lf 15101239497) (lf 114852565098911132447113276)) (node (node (lf 14161207443) (lf 819749698234925100) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1130537660177088582) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 3309861)) (node (node (lf 319523) (lf 900819989085880374) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 1044949472289554446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 109412288176133265261412394) (lf 3424599)) (node (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 114362497417264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896947) (lf 783720904101576748))))) (node (node (node (node (node (lf 286725) (lf 878307492130979886) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651620) (lf 14228062292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322848423038629232654) (lf 1108015258624950320) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16577880243)) (node (node (lf 13490004103) (lf 12885426192) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 138002669142036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15034122440) (lf 1139548160517701820)) (node (node (lf 5704687637) (lf 112161729380396) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 138005085552756) (lf 1564843) (lf 1564843)) (lf 1990851) (lf 3309863)) (node (node (lf 1351717) (lf 12214452278) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9076861011850404134926) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 3473755))) (node (node (node (lf 1597587) (lf 1135014321366990912) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 138001057775643) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 1071971073811923014) (lf 16309182611) (lf 16309182611)) (lf 139104664461493)) (node (node (lf 24740152582149) (lf 8264916051025648255006) (lf 24740152582149) (lf 24740152582149)) (node (lf 1499191) (lf 1130538756467507222) (lf 1499191) (lf 1499191)) (lf 1810525) (lf 3187075)) (node (node (lf 118208171532435) (lf 819750797746552878) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 936830095480487944) (lf 16980123837) (lf 16980123837)) (lf 16443613413) (lf 3473717)) (node (node (lf 10846928735012479320070) (lf 12885540928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477237857281671176) (lf 936839992024809494) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 139104396091565) (lf 3260777))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 1130538755527983112) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14832803989) (lf 135805928259798)) (node (node (lf 43433863667727) (lf 9297978755151535980574) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 138001997414448) (lf 135801968320663) (lf 135801968320663)) (lf 6510338135) (lf 3178765)) (node (node (lf 153935386165256) (lf 11677581358) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953575583) (lf 9076861008551869251592) (lf 12953575583) (lf 12953575583)) (lf 16040927463) (lf 3408193)) (node (node (lf 11208532105) (lf 117661166649416) (lf 11208532105) (lf 11208532105)) (node (lf 15638077641) (lf 9076861016248450646038) (lf 15638077641) (lf 15638077641)) (lf 131957436268774) (lf 3187075))) (node (node (node (lf 4764917767) (lf 864786790262095888) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333678096) (lf 1130494775464869902) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14967038151) (lf 13872496543863466164280)) (node (node (lf 1224988445433233416) (lf 8265105202209998159902) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11511308769138242404404) (lf 138002669535300) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 827459) (lf 3490073)) (node (node (lf 12819095703) (lf 1008905279020580916) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 936838891976294414) (lf 1728707) (lf 1728707)) (lf 13282196226605860044872) (lf 3457357)) (node (node (lf 3154485291) (lf 131955086458956) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 936856485773213734) (lf 112713566560397) (lf 112713566560397)) (lf 132507192107241) (lf 131952334995472)))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 14362280022) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 1098992670636671032) (lf 132505178579145) (lf 132505178579145)) (lf 68727329415253)) (node (node (lf 1006739467) (lf 13690830864) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 1130494776001740822) (lf 134702322573477) (lf 134702322573477)) (lf 1007711) (lf 8389599297)) (node (node (lf 14295408773) (lf 123156845821996) (lf 14295408773) (lf 14295408773)) (node (lf 2056363) (lf 1130537662458789992) (lf 2056363) (lf 2056363)) (lf 7852597349) (lf 3457325)) (node (node (lf 10773348927598900822020) (lf 117659958689846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 114359141793812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 1130484879457419272) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734814781461) (lf 1099005866386817128) (lf 46734814781461) (lf 46734814781461)) (lf 1135041812513849524)) (node (node (lf 11610988683) (lf 8855220868584682405918) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508519) (lf 137999849750566) (lf 65424767508519) (lf 65424767508519)) (lf 6241820749) (lf 3449251)) (node (node (lf 118209782210711) (lf 8855301942174068244526) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548461) (lf 936839991085285384) (lf 1548461) (lf 1548461)) (lf 16443547813) (lf 3408183)) (node (node (lf 88859811120685952352403462) (lf 117660629778496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1062931982679670806) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007368016167116) (lf 3309933))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1130494775330652172) (lf 35737416622125) (lf 35737416622125)) (lf 134704470204565) (lf 135805122822326)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 138004682096688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376054815) (lf 3244303)) (node (node (lf 221195) (lf 131953073193006) (lf 221195) (lf 221195)) (node (lf 864796144030826654) (lf 936839991353720844) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577847527) (lf 3522881)) (node (node (lf 15637733513) (lf 9298239987019668127816) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 936849888569131044) (lf 1663051) (lf 1663051)) (lf 131957436235950) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1135002771930857488) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 1130511268139532302) (lf 12282405043) (lf 12282405043)) (lf 14430036119) (lf 1007723)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 1130537660042870852) (lf 105565532897460) (lf 105565532897460)) (lf 106994141370981130044981282) (lf 3440927)) (node (node (lf 999903581552427150) (lf 123157382692916) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926090784102505085681668) (lf 114358739140622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257865) (lf 3408207)) (node (node (lf 11745452171) (lf 15033172046) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 9076861025044543668262) (lf 114912724033677) (lf 114912724033677)) (lf 132507124990184) (lf 783715955963707422)))) (node (node (node (node (lf 1138823) (lf 100066497511478) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 15033368672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131956429430988) (lf 1044949475913433156) (lf 131956429430988) (lf 131956429430988)) (lf 66528305913909)) (node (node (lf 13624254603) (lf 1135023662652096528) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 1130511268676403222) (lf 134702591025317) (lf 134702591025317)) (lf 1810635) (lf 8121098337)) (node (node (lf 3691175955) (lf 138550008840236) (lf 3691175955) (lf 3691175955)) (node (lf 8389140541) (lf 1108015258624950299) (lf 8389140541) (lf 8389140541)) (lf 7315693637) (lf 3506479)) (node (node (lf 12148056197) (lf 1135007169977974838) (lf 12148056197) (lf 12148056197)) (node (lf 1035937878814244998) (lf 1044949472692207636) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507057873101) (lf 3539297))) (node (node (node (lf 2483134469) (lf 14228414548) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 1130504670667014152) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200348022960848916) (lf 1108019662711341172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2023543)) (node (node (lf 13758734477) (lf 7822230222052832739358) (lf 13758734477) (lf 13758734477)) (node (lf 93694038668630720082395158) (lf 138002669289510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16980386013) (lf 3178761)) (node (node (lf 963870385950048390) (lf 8855337970971087274030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 936849886690082824) (lf 4362592311) (lf 4362592311)) (lf 7986815079) (lf 3309881)) (node (node (lf 12282290311) (lf 9298239982621621616704) (lf 12282290311) (lf 12282290311)) (node (lf 15638012103) (lf 9002839852772854530070) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3482023))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446959) (lf 1130512367516958732) (lf 62126769446959) (lf 62126769446959)) (lf 65426781003799) (lf 66528440393785)) (node (node (lf 95668115988618) (lf 1008893184392675358) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825655861) (lf 1130512370469748792) (lf 3825655861) (lf 3825655861)) (lf 14967038111) (lf 3457297)) (node (node (lf 14832279693) (lf 8264961099116549947444) (lf 14832279693) (lf 14832279693)) (node (lf 12953575609) (lf 936856484028383244) (lf 12953575609) (lf 12953575609)) (lf 16577781927) (lf 3293509)) (node (node (lf 15637880969) (lf 138551887888456) (lf 15637880969) (lf 15637880969)) (node (lf 13758980235) (lf 1062963872275464228) (lf 13758980235) (lf 13758980235)) (lf 62129856946225) (lf 3244417))) (node (node (node (lf 13355835527) (lf 954862082686615568) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 1130534357884059662) (lf 16308953267) (lf 16308953267)) (lf 15101255893) (lf 2072701)) (node (node (lf 12013707411) (lf 8264925065921484406828) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 1130531063107223622) (lf 516139) (lf 516139)) (lf 1876163) (lf 3178789)) (node (node (lf 1843393) (lf 8265006136212335362102) (lf 1843393) (lf 1843393)) (node (lf 117111747322053) (lf 9002839848374808018958) (lf 117111747322053) (lf 117111747322053)) (lf 1080992019110461640) (lf 3424597)) (node (node (lf 26941055131685) (lf 16912449614) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1098979471933243440) (lf 130305886822541) (lf 130305886822541)) (lf 132506990739664) (lf 89620801847326)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 138554572243056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102158438002440724053245970) (lf 9076843027138708570180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 112434676557187077582389300)) (node (node (lf 909820592747806859) (lf 16107044880) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002857885867424759972) (lf 1130531059885998102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728715) (lf 1729450434685173824)) (node (node (lf 5838725143) (lf 7527091332868290822190) (lf 5838725143) (lf 5838725143)) (node (lf 11658900736126696718380) (lf 1130538762373087342) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 15906709733) (lf 3309873)) (node (node (lf 8412526040113556504708) (lf 9298059838636526469184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 9076861015148939018260) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091621) (lf 3342691))) (node (node (node (lf 4630814725) (lf 1135030264486920288) (lf 4630814725) (lf 4630814725)) (node (lf 131404458746023) (lf 1130531058946473992) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916693) (lf 9076897092324469669996) (lf 14295916693) (lf 14295916693)) (lf 13798705064518622167094)) (node (node (lf 25840603766799) (lf 7084369466302363254814) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 1130537658029604902) (lf 101717107859607) (lf 101717107859607)) (lf 1810645) (lf 3326217)) (node (node (lf 3825393685) (lf 1008901980485697582) (lf 3825393685) (lf 3825393685)) (node (lf 4228309023) (lf 1044949471886901256) (lf 4228309023) (lf 4228309023)) (lf 7449927719) (lf 3506491)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 1044949472826425366) (lf 128107132035269) (lf 128107132035269)) (lf 13503521126143666798638) (lf 3277175))) (node (node (node (lf 1543626759) (lf 10603446288) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446929) (lf 1130537656284774412) (lf 62126769446929) (lf 62126769446929)) (lf 12618104422856248573974) (lf 8121131113)) (node (node (lf 26939175854093) (lf 10603839518) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639543) (lf 1130534360702631992) (lf 8120639543) (lf 8120639543)) (lf 1843421) (lf 3391763)) (node (node (lf 10551960965571011592206) (lf 8265006135112823734324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 936830095883141134) (lf 680003) (lf 680003)) (lf 108807751488355205487820872) (lf 3342663)) (node (node (lf 1044936279761125512) (lf 117661435084876) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12249124504285601153036) (lf 9076861023945032040484) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7584194665) (lf 95668450738192))) (node (node (node (lf 7305658333200028598407) (lf 12214255632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 1130494775867523092) (lf 31339638464533) (lf 31339638464533)) (lf 123159665344712) (lf 139104664527037)) (node (node (lf 14161436819) (lf 100067101294636) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 1130538759688732742) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 3162407)) (node (node (lf 1351843) (lf 109963377180726) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1071971070053826574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3539287)) (node (node (lf 59926672416805) (lf 1080980466855444564) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 129756331606064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 918841537910636588))))) (node (node (node (node (node (lf 548871) (lf 95668451000366) (lf 548871) (lf 548871)) (node (lf 90673421184014633310388236) (lf 138552693194836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322920480632667160590) (lf 936856486981173304) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16309182643)) (node (node (lf 13490004101) (lf 963880277192015888) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 1130531059751780372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761939) (lf 9335178535360133824700)) (node (node (lf 12147925139) (lf 11543363628) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 138005219770486) (lf 2056383) (lf 2056383)) (lf 8929278100447367282850) (lf 3326247)) (node (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 9076897040647423164430) (lf 47834058006599) (lf 47834058006599)) (lf 15772246187) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 16846028827) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 1098992671576195142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664330421)) (node (node (lf 42334217707533) (lf 94568603549726) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508531) (lf 114360215437339) (lf 65424767508531) (lf 65424767508531)) (lf 6510321749) (lf 3195139)) (node (node (lf 118209782145171) (lf 100067235512366) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 6789077433839769534472) (lf 12685058221) (lf 12685058221)) (lf 15906676933) (lf 3506485)) (node (node (lf 10847144912193109418018) (lf 954868682172563520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614661) (lf 8560036930209727168534) (lf 114912455614661) (lf 114912455614661)) (lf 132507057627309) (lf 3309929))) (node (node (node (lf 10000375941) (lf 131949449314339) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 1130481581190922252) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 16443416773) (lf 135805928259766)) (node (node (lf 81604190059559036492267526) (lf 100066161770526) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010591510958326464662) (lf 16846028848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338127) (lf 3195149)) (node (node (lf 153935386148872) (lf 123156980039726) (lf 153935386148872) (lf 153935386148872)) (node (lf 12819292335) (lf 936826797213990924) (lf 12819292335) (lf 12819292335)) (lf 16577798375) (lf 3440961)) (node (node (lf 15637733541) (lf 9298167929425630068808) (lf 15637733541) (lf 15637733541)) (node (lf 14027399305) (lf 936839992964333604) (lf 14027399305) (lf 14027399305)) (lf 1080995317913796782) (lf 3219847))) (node (node (node (lf 4765048839) (lf 900815587817930768) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 78073580355598) (lf 1466419) (lf 1466419)) (lf 16577716439) (lf 2056315)) (node (node (lf 1225005488064806924) (lf 963857189729648670) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12416639157) (lf 1130531062973005892) (lf 12416639157) (lf 12416639157)) (lf 827427) (lf 3522841)) (node (node (lf 14966579351) (lf 8265096207105371308084) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 747675606690611214) (lf 1613893) (lf 1613893)) (lf 13282196226605860028488) (lf 3490125)) (node (node (lf 11745468587) (lf 13691191372) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 936857585284857894) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107217) (lf 10939727888)))) (node (node (node (node (lf 1204357) (lf 1080962877555081268) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 138552827412566) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353741) (lf 1107999869891428408) (lf 132506252353741) (lf 132506252353741)) (lf 64329148440629)) (node (node (lf 80396297311661228071944203) (lf 8053702672) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702322573461) (lf 82471626866710) (lf 134702322573461) (lf 134702322573461)) (lf 680011) (lf 8389533793)) (node (node (lf 14295670933) (lf 1080958476622889004) (lf 14295670933) (lf 14295670933)) (node (lf 1126004373065187498) (lf 1130538761970434152) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7047258181) (lf 3506477)) (node (node (lf 12148121765) (lf 1008906380142968886) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 936849887495389204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68726792233005) (lf 3408225))) (node (node (node (lf 2483101701) (lf 10939727950) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 1130485978969063432) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045637) (lf 1108013065641574504) (lf 64327672045637) (lf 64327672045637)) (lf 1103514964915290292)) (node (node (lf 13758472331) (lf 783713204634501150) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508503) (lf 1130504672680280102) (lf 65424767508503) (lf 65424767508503)) (lf 8389369941) (lf 3482023)) (node (node (lf 819742003734659206) (lf 864786794020339758) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 114358336487432) (lf 16980091053) (lf 16980091053)) (lf 15369543845) (lf 3424567)) (node (node (lf 12282355879) (lf 1008911877701107776) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 1098960780235505686) (lf 14027399367) (lf 14027399367)) (lf 9298240007368016167084) (lf 3162479))) (node (node (node (lf 13221666949) (lf 138549404860536) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365777) (lf 137998104920076) (lf 26941189365777) (lf 26941189365777)) (lf 9003002017000365523092) (lf 1112522164304265398)) (node (node (lf 783713206178758790) (lf 109961766567966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 138005084799024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6375989279) (lf 3375377)) (node (node (lf 1220749) (lf 11677925422) (lf 1220749) (lf 1220749)) (node (lf 1581121) (lf 114358604922892) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3547567)) (node (node (lf 12416491657) (lf 131954818023496) (lf 12416491657) (lf 12416491657)) (node (lf 5302231115) (lf 936856485638996004) (lf 5302231115) (lf 5302231115)) (lf 131407344877742) (lf 3441021))) (node (node (node (lf 13355786375) (lf 11677319184) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 1130512367651176462) (lf 12148170899) (lf 12148170899)) (lf 16577650839) (lf 2072827)) (node (node (lf 1543675923) (lf 1134993975838441502) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 1130538759554515012) (lf 516157) (lf 516157)) (lf 1892581) (lf 3473695)) (node (node (lf 1581215) (lf 131953475846196) (lf 1581215) (lf 1581215)) (node (lf 97926681079912863791333380) (lf 1107963581577953294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789388489) (lf 3457359)) (node (node (lf 15772016811) (lf 16107044942) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 891813885987192880) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367919587536) (lf 810737553727979550)))) (node (node (node (node (lf 1204359) (lf 1008906383028650038) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 138553498501216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131956429430984) (lf 1071971073677705284) (lf 131956429430984) (lf 131956429430984)) (lf 68727329300533)) (node (node (lf 11476787339) (lf 14362001424) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1130512368188047382) (lf 134702591025301) (lf 134702591025301)) (lf 2056413) (lf 8121098305)) (node (node (lf 5838659603) (lf 98967723868206) (lf 5838659603) (lf 5838659603)) (node (lf 4094074925) (lf 1108015258960576620) (lf 4094074925) (lf 4094074925)) (lf 7852564549) (lf 3178801)) (node (node (lf 15369412773) (lf 12214796342) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 1107999867475509268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057873069) (lf 3162467))) (node (node (node (lf 4630618117) (lf 123153356161059) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 1130511267736879112) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 9076861061328427384936) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 66528440377399)) (node (node (lf 918828891447050372) (lf 810734802398773278) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 1130531060959739942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843421) (lf 3211529)) (node (node (lf 963870386419851398) (lf 109962840309806) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 9076626821371245559816) (lf 4362592303) (lf 4362592303)) (lf 7047274567) (lf 3359035)) (node (node (lf 15503646887) (lf 131954281152576) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 9076626829067826954262) (lf 13490512009) (lf 13490512009)) (lf 62129856700463) (lf 3195253))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688721) (lf 138002669076492) (lf 62125695688721) (lf 62125695688721)) (lf 65426780905495) (lf 8121147497)) (node (node (lf 95668115988614) (lf 1080950779504345118) (lf 95668115988614) (lf 95668115988614)) (node (lf 66524279136309) (lf 138002669436984) (lf 66524279136309) (lf 66524279136309)) (lf 1843297) (lf 3490065)) (node (node (lf 120958896734348) (lf 819754096281436212) (lf 120958896734348) (lf 120958896734348)) (node (lf 106115624304824) (lf 936857583540027404) (lf 106115624304824) (lf 106115624304824)) (lf 15503777959) (lf 3162439)) (node (node (lf 101166211170440) (lf 1008918473160114252) (lf 101166211170440) (lf 101166211170440)) (node (lf 1053954476615417994) (lf 1071971071530221604) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7584211049) (lf 3342721))) (node (node (node (lf 11208417415) (lf 98964099989520) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 1130537656418992142) (lf 16308920467) (lf 16308920467)) (lf 14430150857) (lf 8389566573)) (node (node (lf 14161191059) (lf 9297969755648862617644) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 1130533262130511942) (lf 417835) (lf 417835)) (lf 1876131) (lf 3195173)) (node (node (lf 15033958558) (lf 864791192066850870) (lf 15033958558) (lf 15033958558)) (node (lf 112713432342661) (lf 936856484162600974) (lf 112713432342661) (lf 112713432342661)) (lf 1925227) (lf 3490133)) (node (node (lf 26941055131661) (lf 1008922872817385556) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1107986671322202160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1990771) (lf 1134996726899245086)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 16912449656) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9076861041537218084932) (lf 14430150867) (lf 14430150867)) (lf 139104664576213)) (node (node (lf 1155085) (lf 138546787581968) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1130533258909286422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056403) (lf 1729448235124916288)) (node (node (lf 5838921751) (lf 819750794927980590) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 1130538762775740532) (lf 12953559221) (lf 12953559221)) (lf 16443580645) (lf 3375413)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9076897043945958047764) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823949) (lf 3178857))) (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 1130533257969762312) (lf 131403384938639) (lf 131403384938639)) (lf 134704470319253) (lf 113038991888536552793096246)) (node (node (lf 43432789811215) (lf 8264961087021922041886) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 1130538757541249062) (lf 135802102669479) (lf 135802102669479)) (lf 16980353229) (lf 3358987)) (node (node (lf 3825393673) (lf 1080959575597367342) (lf 3825393673) (lf 3825393673)) (node (lf 4228243487) (lf 1071971069651173384) (lf 4228243487) (lf 4228243487)) (lf 7986798663) (lf 3277117)) (node (node (lf 127005338427527) (lf 112163608428616) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 1107999867609726998) (lf 114912455598217) (lf 114912455598217)) (lf 13503521126143398363182) (lf 3342711))) (node (node (node (lf 2617368583) (lf 1008900880973791248) (lf 2617368583) (lf 2617368583)) (node (lf 11215908654132681342992) (lf 1130538755796418572) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14430134471) (lf 8121131065)) (node (node (lf 26939175854089) (lf 954849990474891294) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543157) (lf 1130537659237564472) (lf 4362543157) (lf 4362543157)) (lf 15101305041) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 864790092555223092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 675618012652552206) (lf 1614019) (lf 1614019)) (lf 13282196226605860044900) (lf 3457353)) (node (node (lf 127555698213000) (lf 1008918474770874444) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912724082885) (lf 828753594659766310) (lf 114912724082885) (lf 114912724082885)) (lf 62129722695729) (lf 105564055535632))) (node (node (node (lf 1122313) (lf 900825483422728208) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 137998641790996) (lf 64325255864357) (lf 64325255864357)) (lf 15034138836) (lf 1139548161054703836)) (node (node (lf 945853788350218387) (lf 8265006130714777223212) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548459) (lf 138004280246376) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 3211559)) (node (node (lf 1368227) (lf 8265060179407863906358) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1098992667818098702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 3359067)) (node (node (lf 33538393350157) (lf 9298239993616737894484) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028197556295) (lf 130855843250224) (lf 61028197556295) (lf 61028197556295)) (lf 16443662547) (lf 94568939716652))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080959579020197934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 123159664394326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879339945998) (lf 936857586492817464) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9224480056519836713138)) (node (node (lf 109960357789828) (lf 109959216431120) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 1130537656821645332) (lf 101716973740197) (lf 101716973740197)) (lf 761931) (lf 8389599345)) (node (node (lf 14295408787) (lf 117659287601196) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 1130533264412213352) (lf 1466539) (lf 1466539)) (lf 1876069) (lf 3375405)) (node (node (lf 10773132750418740527108) (lf 8265105215404137693238) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 936831195797438484) (lf 56630687948871) (lf 56630687948871)) (lf 1941613) (lf 3539291))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 138005084799003) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1107999870830952518) (lf 1744981) (lf 1744981)) (lf 1135041812513980628)) (node (node (lf 9887797105876965343236) (lf 7084333437505344225310) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65425170178103) (lf 114360216150052) (lf 65425170178103) (lf 65425170178103)) (lf 6510321741) (lf 3219847)) (node (node (lf 100615985488007) (lf 864786791201767470) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548469) (lf 936831194992132104) (lf 1548469) (lf 1548469)) (lf 15906676901) (lf 3522869)) (node (node (lf 10847144907794593103878) (lf 9298113881832055013440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 828744798566744086) (lf 13490512069) (lf 13490512069)) (lf 139104127590573) (lf 3342697))) (node (node (node (lf 11074117765) (lf 131949449314371) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 1130484879725854732) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14295802005) (lf 135805928128694)) (node (node (lf 81605370723237347941498886) (lf 864777995108745246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651925158) (lf 138004279394352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338079) (lf 3244301)) (node (node (lf 253979) (lf 1080959576134516782) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 936831195260567564) (lf 12819292319) (lf 12819292319)) (lf 15638257863) (lf 3473729)) (node (node (lf 12416508041) (lf 123158724870216) (lf 12416508041) (lf 12416508041)) (node (lf 15638012041) (lf 828752495148138532) (lf 15638012041) (lf 15638012041)) (lf 1080995317913796782) (lf 3375485))) (node (node (node (lf 9597689991) (lf 1008901980485435408) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 137998239137806) (lf 3691421747) (lf 3691421747)) (lf 14967038103) (lf 1024123)) (node (node (lf 1225005488064806920) (lf 117658348077086) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12953526455) (lf 1130533261996294212) (lf 12953526455) (lf 12953526455)) (lf 876647) (lf 3359007)) (node (node (lf 12819095695) (lf 1008905280631341108) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 936839991487938574) (lf 46734412161093) (lf 46734412161093)) (lf 132506789404873) (lf 3539277)) (node (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 1071971071664439334) (lf 121510062301381) (lf 121510062301381)) (lf 132507192074449) (lf 1335312)))) (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 131956428636256) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 9076861034940148318264) (lf 132506252353737) (lf 132506252353737)) (lf 68727597867093)) (node (node (lf 9597722763) (lf 638992) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 137998776008726) (lf 103916265447589) (lf 103916265447589)) (lf 104576584825608356753915930) (lf 8389533761)) (node (node (lf 954862087049461892) (lf 131952938975276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 1130534364192292972) (lf 4362575925) (lf 4362575925)) (lf 7047258149) (lf 3359023)) (node (node (lf 11611185285) (lf 123157516910646) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575462789314) (lf 936856484565254164) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 110016382146554406048989228) (lf 3473761))) (node (node (node (lf 4630585349) (lf 138549404860494) (lf 4630585349) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 1130494775062216712) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132995510293) (lf 1108015264664830060) (lf 51132995510293) (lf 51132995510293)) (lf 9298262528114529304756)) (node (node (lf 11610988677) (lf 9297942726354516951070) (lf 11610988677) (lf 11610988677)) (node (lf 30239992635415) (lf 1130511269750145062) (lf 30239992635415) (lf 30239992635415)) (lf 8389369933) (lf 3514795)) (node (node (lf 963857191810515078) (lf 9298023799943902789678) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2072765) (lf 1062924286098276360) (lf 2072765) (lf 2072765)) (lf 1892455) (lf 3506487)) (node (node (lf 11745419399) (lf 123158187999296) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 1107967979624464406) (lf 128107132035271) (lf 128107132035271)) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 13221798021) (lf 1335416) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 1130504670935449612) (lf 62125695688749) (lf 62125695688749)) (lf 1761367) (lf 8121147509)) (node (node (lf 86871016292486) (lf 8265060166213724373022) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 138005219033136) (lf 1515577) (lf 1515577)) (lf 15101321431) (lf 3408145)) (node (node (lf 1548429) (lf 138550143057966) (lf 1548429) (lf 1548429)) (node (lf 4362543153) (lf 936849886958518284) (lf 4362543153) (lf 4362543153)) (lf 16040911015) (lf 3178821)) (node (node (lf 15637880997) (lf 1135017065582624840) (lf 15637880997) (lf 15637880997)) (node (lf 7181279307) (lf 936857585150640164) (lf 7181279307) (lf 7181279307)) (lf 1974385) (lf 3473789))) (node (node (node (lf 10134610055) (lf 864790088797028368) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 138002669092878) (lf 16308936883) (lf 16308936883)) (lf 135804116066455) (lf 2056435)) (node (node (lf 82814444134824463330082835) (lf 10604183582) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499755) (lf 114362497417243) (lf 499755) (lf 499755)) (lf 1925349) (lf 3490079)) (node (node (lf 1843359) (lf 12080578612) (lf 1843359) (lf 1843359)) (node (lf 97926681115941660810297348) (lf 936849887092736014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145189) (lf 3162451)) (node (node (lf 8633859947400709554314) (lf 138546787582030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 114361557778480) (lf 130306960629957) (lf 130306960629957)) (lf 132507124990160) (lf 819744752982736926)))) (node (node (node (node (lf 1335431) (lf 1008913531129298998) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1135039055815180400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653896) (lf 1098992671441977412) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 68727329169461)) (node (node (lf 13624270987) (lf 123153356161040) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 114359275839510) (lf 134702322458773) (lf 134702322458773)) (lf 1827019) (lf 8120967233)) (node (node (lf 2080563207) (lf 7084369475098456277038) (lf 2080563207) (lf 2080563207)) (node (lf 8389107765) (lf 1130538762238869612) (lf 8389107765) (lf 8389107765)) (lf 7852564517) (lf 3211569)) (node (node (lf 15369281669) (lf 138550679928886) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 9003056024455457079316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104127639757) (lf 3195235))) (node (node (node (lf 2483200005) (lf 123156242038880) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 1130512367248523272) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916741) (lf 9076897090125446414440) (lf 14295916741) (lf 14295916741)) (lf 66528440148023)) (node (node (lf 1171471) (lf 9297969747952281223198) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 1130533259983028262) (lf 105015777091735) (lf 105015777091735)) (lf 14832804045) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 8265060175009817395246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 936856483759947784) (lf 4362592287) (lf 4362592287)) (lf 7047274535) (lf 3391803)) (node (node (lf 15503515783) (lf 1135012667536113728) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 936856484699471894) (lf 128106595147913) (lf 128106595147913)) (lf 61030076637231) (lf 3162487))) (node (node (node (lf 2617319431) (lf 819741997224149008) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605713) (lf 1130531059214909452) (lf 35737416605713) (lf 35737416605713)) (lf 12618104422856248672278) (lf 8121147449)) (node (node (lf 783713206178758790) (lf 86869472296990) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543159) (lf 1130531062167699512) (lf 4362543159) (lf 4362543159)) (lf 193520556818524) (lf 3522833)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1062963870664851468) (lf 565315) (lf 565315)) (lf 9076870068535266164902) (lf 3211591)) (node (node (lf 127555698213028) (lf 13690847308) (lf 127555698213028) (lf 127555698213028)) (node (lf 1679437) (lf 1098992669294493732) (lf 1679437) (lf 1679437)) (lf 62129856913457) (lf 89620801110032))) (node (node (node (lf 13355901063) (lf 1135006070465789968) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 1130538755930636302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101255881) (lf 8389566557)) (node (node (lf 12013723795) (lf 8264961094718503436332) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1130534361642156102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925351) (lf 3227941)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 936857583674245134) (lf 117111747289221) (lf 117111747289221)) (lf 7449976939) (lf 3408215)) (node (node (lf 24741897609229) (lf 9298167936022699835476) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 114362363183152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986913395) (lf 10940039198)))) (node (node (node (node (lf 1597579) (lf 105564055994432) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 137998641618964) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 1044949476047650886) (lf 16309215443) (lf 16309215443)) (lf 139104664576181)) (node (node (lf 24740152582155) (lf 983056) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002839869819446395028) (lf 1130534358420930582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056395) (lf 14167657960940944228416)) (node (node (lf 47832446984211) (lf 7896026214343152943150) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 936825697433911304) (lf 12953559213) (lf 12953559213)) (lf 15638241477) (lf 3391797)) (node (node (lf 30239724199943) (lf 918839885153534016) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 936838892513165334) (lf 57729259986953) (lf 57729259986953)) (lf 132507057823917) (lf 3211625))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (node (lf 131404458745999) (lf 1130534357481406472) (lf 131404458745999) (lf 131404458745999)) (lf 14832804037) (lf 13798700558169410289718)) (node (node (lf 43433863553039) (lf 8855256897381701435422) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669463) (lf 138001057775664) (lf 135802102669463) (lf 135802102669463)) (lf 1810637) (lf 3391755)) (node (node (lf 3825377289) (lf 95665565319214) (lf 3825377289) (lf 3825377289)) (node (lf 12953575607) (lf 1098992667415445512) (lf 12953575607) (lf 12953575607)) (lf 7986798631) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 13422411848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 9003056025554968707094) (lf 15638012101) (lf 15638012101)) (lf 132507192090799) (lf 3424633))) (node (node (node (lf 4764852231) (lf 94566053412880) (lf 4764852231) (lf 4764852231)) (node (lf 11216124835161333678124) (lf 1130484879860072462) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16577650899) (lf 66528306077753)) (node (node (lf 26939175837705) (lf 9298113863140357341214) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639541) (lf 1130538758749208632) (lf 8120639541) (lf 8120639541)) (lf 1843409) (lf 3408153)) (node (node (lf 10551960982613777399822) (lf 9298023803242437673012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 6789077437138304417806) (lf 1630403) (lf 1630403)) (lf 13282160193960349040712) (lf 3375437)) (node (node (lf 127555698196616) (lf 9298167931624653324364) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912724082829) (lf 114360349753382) (lf 114912724082829) (lf 114912724082829)) (lf 7584194609) (lf 107215269134352))) (node (node (node (lf 4899086345) (lf 1008911876090232848) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864341) (lf 1130511268542185492) (lf 64325255864341) (lf 64325255864341)) (lf 14363033800) (lf 1139548161054703804)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 138004548681836) (lf 2056381) (lf 2056381)) (lf 1990891) (lf 3227943)) (node (node (lf 1400995) (lf 112162400469046) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1107999867072856078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726059) (lf 3391835)) (node (node (lf 59926672416781) (lf 131955623329876) (lf 59926672416781) (lf 59926672416781)) (node (lf 61029271330887) (lf 134154378182704) (lf 61029271330887) (lf 61029271330887)) (lf 16443662515) (lf 1135001675037114412))))))
set_option maxRecDepth 524288 in
private def p23755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3045e28d8b1b232f6429e8d3907162e7c22781c9179601646c180810d6a1f143a88359027e2e2468a8bc91b1e11f40b8834f1101363e213844706de2f326c6c34f1791362e02c8d8301021ae43c4871b01822f146c48b9f0bbe0af409e8bca8bbf15240be81bf039208745e485df179536262a4817d03920b0c5e581bf043a2f242efc5df1b0f0d3c13140c180b2360c04080c10c95360e013802f0056360a325cbd90a8205e41ac86b50d761ae43e2873f0f121e5c3ad8703071606a40d38639043a13ac2ba857717aa150c2e640c18a8205e402c80c1173e361435c864b0f120a8c38181a89b0b020409c8027005e360e5c48bcd088e0d7428f8d7d877e0dfa325c5450a820d6435d873f0eb60e2c227864a818315040bc805906b211b46be82bf026204cc07580f1171200ac0408cf30d6a1ae43e287890d4a1c0c00381a7018236060b08b629afb15040bc8059179635f415181a90df61f0c3598081027e34ec6bfc14d171135f65e5846d027e04cc0788b889af707245e24d798446069a6bbc35902f215040d4838b0546113c3244d758eb2358c0d34be5978a05e45f28bc9044617740d38d3f9a7e1c126b9c65b17ad35c615f846d0c8d35be2a5865b193a2f5a6b6c11d071535ae5eb8431171135a609e8b9e9acf002400a8d6588920a540874d638f121c0a6b0c65517b1357e28485609abb152c3268d5b89fe17326acc46708c212826abc7890f4935562b08d011aa7339c3ce4d51844a069a6a7c4ff0c4d35360b081309a9701e463b4d498a521114677479586ba1e526a3c055005e020409c80df1a8b2e246a1c14d1691350615888f49a7f1cfc3d3855c9a7b0e641d385610a1a2f3269dc02d00522d2269cc53d08aa0e2a69bc7890d710b2e2a8806d07290b261648301059534d601e8d0c9a67016c045800691eb05e447a4d3182f20aac0d48cf70ac534be0bc8223034e0314696c6ff1a571ee43654d2988d60e52693c00d001204b2692c009025d23d629b806103511ede1af838e854301cc1c9429f85420bec14f463b88d20e3a318c3bb0a3e15ca09ac313061e0c4447a4131826a0054098455b8a66142c2fb855b0f3a1f0c3db863a8c5718c4278862a9a471f3c385c7b30e15269e3088613134d348629a85609a3f078c1184d1d8a5a066a68dc2c3057e075a68cc57b0b89345e1a282c49a2b03c40974d138e7e1e9a5f2c5350a6e2f92688c0f1021d343e04780cc9a1b023c05a46478c8e13e43254d0b82fa154c0df4cd986823362396c7c10e5934263e287b49a0f023c0674d0582fe079c0124cf380b233ca681c2ab035134061ac838899ff02240684cfd86b201941c54cfb82fa153c28248778b921aca439ccfb10ee183c4394cfb8c22184c44946f581021bd43e286b48e331ee438c4cf98abe069c67bc5c90f3933d63e1871499e70d641c480810eaa1f0c3594cb9802a32e2678c1e504811dce3e0877299df0d741e0804306fd33b6282866f0c021282675c35902f21bec3aa81a90c6e0e2a3dfc3bf0ae51aae35587be99d30d5c1b64ce78f861d520c4c17703113396034808699c7150c2b94ce18cde17f42504cdf8c4a1a0266ec147067604640ae4cdb828e0cf4061815e8c43188430e850499b307941234cd78996051c08d815b19ab115c63186ea99a7283c3438a1299a326bc507868f14291a0e25e8682999f19b434086830bf6148c2824ccd809a0dea353c0070d4e1a92665c09307be02d21cbc077072d1b863e086e0872f0d7c2378551072d332628f8378998f175c2988562998b143c0c44c9586be3252661c44908f933062348394997f025411980cc997b058465dc12f1973006c0674c8d896a05d2002c0050002323265bc273061932d613582c69963058465880cc996711ac1cb4cb1803604ba657c7c30f3932b6078813299370d7c64d44dd89ba0f9c20847ad8f861eb2655ca73094132a6650879e994f14b4027837c8ea71e243a94ca582c2328e096801b019932863e286f4993f05840694c9d8bf6192264dc46b075a0e4264cc3af192f151c6434c9588d60eb41ca4c9381e60c32648c0f1191f012c14b810e98f7058463d4c8d8a1a158462f836e9917128417f815499130d7c1c84c8786be0e4a642c54d0aaa090a63bc35f18ed320e0c78024826f006c09b4c8192221a244894c6f86820d52373cc6f0dcd31fe2018c7d8d5a1bb263dc0cf003604b263cc57b0b8531de2aa839298eb05f40df4c7381ee04b2638c0f1025931be3e8878a8217042c083802498db0d7c1cb4c6b86be15541cb4c6982fa15540df43f5896210241fa46c78f721b1a3b4c7d10ed11c9e2fd86268d631ac43934c6789660ca4632c66d0d051db63e287508d5b1ab43b647098f961c22631c6ab0ef1318618f8c5098bf1d443e2879e98bb15ec2d647cd8e421f043e64c5b83ca090a62cc4f909fe170a62bc4ed09de170a62ac54b0c89314e0bf8181061931460f282188dab0f4c25046af8d5e1b52627c18d064a084a38fc7cb0e3d31361b083630941312e20c8456989301dc1c94c4784d631160f2832506191e56294837e8b971bcc2e4c7c30df503562e484f70b95034e069801301a91d2e358874a8d471a8c3ca84ea8e231ecc388470f8fa21c3a3e4c7cb0f91310e3a08c418fa21b9a377c7910ddd30fe1928214987b13ac3ce87c30f29) (q (ReplayFast.packedGroup 6 0x13965e78b29179601440fe807500de2f145b1813f1712139406c8d4289cb15040bc8d8306b2020427286b50d722f643e2878908da1d44381887d0c9611f4151816f026121f61f88d8e876f14e42008d0083570aa432540c197a2030459483b710fa03045948bd103a62f3c5e58d6b173e072c5e28bc903562a9e1e380868357150403281790016003401e8b4901b62d8c0b080cd025a2a9c10e82a303561d626b5c3c71ac7021c01f813b17110ede1af8547076e0e4a6a3c449090534a601f808690fb03045948bd103a621f268cc1ff17a533d61ae837e90fb0f1c5e58887010e0b6c17082df007e21f443c41ab9ac606aa43ec87110fa09ac18e829884c7069c131871b99ea1bea29ec2fd04810efe01e808681832f440608d7b077d04de09b80cc8a230aa40d444e386ba012428843bf979e0efc5e443f1888e11242718bcc877f037c5a480dd16c60fc42838aa90e362f2c0e48bc50a7a2f641df8bcd0a2a2f5c2fd8ceb171204e45cf81611a0711b415f813099d70a54224862c8b6f05e42db47bf81be2d2406e87bf16c5163e2bb858e9983193c5eb4c798a8e0d7c63c4cbb89b6110c2414c79876634a24bcc161019d0fc61f88d7b179d0fc64bc83f117892a9e1ac838b089e32ea552c359056234e432587d59ac61d621f8c3f117b22f2429ec1790a7a016406e80df16c62d243ea87590f121c0c32581a705460ac410e8ca5173d25e65e480df16921c6c6c447d586b234e45cf87bf82c2341a1f8c3f1179114461f9837c87e314441f88d8901ba2d8c09e8b9f058611b46a645118a222f3a3dac1611a1d1c6e09f8d7e87e32f1403e81d501be2d2406e8b63011e150402b81790a8a2aa46c183bf179a0fc438d81a70e670874068471b81be2d241ac86fd0e0a1f1439f87510eb60dbc1c5844f029a32746b5469b88622f5a1f8c05705460afc3258b9f0df61f0c3598d46877f0d7428f83bf00920df41bf83f107c610dc25084650aeb1364240451186be15141d98cc083fb35a45e540c197a207f406044e580ae0aac6ca81a889c714545eb41fd9af607f21d4c5ff061907f627284e1179e01640fe85490a862f145ea8d8301021ae43c487031b26069a0fecbcf0a2201641d48d83010207f45e28575179107f65e480591b0602040e48bcb02fa1ae43c4871b0752138c0df821d1b2207f2271cbd900b2138c6c180810d761cfc3ad8d39173e07245e584e10716113c67983a9035a1a6c2b8865713a11a6e0e48bcb1a322f542008b63027e2e2430ac1611a2914462888bce8aeb139427086b90f121c0c0d3821d044a2f542f18d188a2301641d4850709ca138c2708d8301021aec35c873f0f121d6c3ea87030e661c6c1c5844f0a222f140d38d770bf62f5c28a8bcd0aea1efa288cd8902fa141c5e48d9717ae14545e687bf0b9e36346c8821d0cba06fc34d82a30c2a0b8a1d4cbd30a262f341ae85110a8e0ea2288cbcf17a6144c5e6851117ae138c27080591b060efc22280810d761cfc3ad838b089e11fa3cbc7c50f2e13aa3c2c139173d03065e88d7b018118e60bc80570b6f14fc68142a78af616ba0fac357005e0dba060c0c117a207d41538bc48aeb178c6c98bd4854f2f3c6c1854102f201641ac808119e61ad435d86b90f8a1cfc3c487970eb61c0c1c5864b034e08741538bd90c7213ac2ba85b717aa178c2a185c6854f15040bc81a7043a0d646cf42a5889e0976151813283fb0d3c13185d918f22f520facbd11b122f442a4817d018233ac5e7805906b2146c2c38aa7154a360c04086b50d761ae43e2873f0f121d443da875b0e3625e415181bf043a2f246c887bf179a0dbc1b683d7095636645ec853d054a0a9c679838b079a1324228848f0f0a1df43c887d10e761d7c1ed81f5069e09720fac1fd03ea0bda6ccc21d0546362c5eb864509fe17d42d785ab03e219cc12e82d10c3536462e78d8692f32f3c02c8d8301021aec39f875b0d6a1f143a88ceb06b236446c185491b3225e41df8bcd06de362c5eb8431171204f46cd8b9e9b1717ec3224cff86ba33fa675cbcf1b162f2c0e48bc51b0615040bc80591b3a069c10e8359010233cc35a86bb0d661f1439f87c30f2e1d6c6758bd91b3f15146bb84ff0bea13ac2db8bd50bc6171a6cec0591b2b1bec3e186b31b0602026c5c0591b06020435d86b90d661cfc3c487c30eb61c0c6ca8bc50a8233ac5ec85451b1635da6cacd951b3204f409f8b9f1712366e2368cac9b330b0c6b44d978bf604f432482c3173d03065e88d7b0181364e1128bc89b1307245e54d8183da0c321d4c3a9072535f60bc853f056206a26bdc54706be0ecc1c945df8bea17dc5eb851d0c5903065e98bd1179e0d6402c8d8301021aec35c873f0f121d6c38185df0546192c5e280c117960af415d8bd91a722e7a060cbd1018235a267fc04d1af9030602c8d8301021ae43c487030bbe0a8c3258bc501821c6c6c48d948c9705e42a081a88bbf030402c8d8301021ae43c4871b0e061aec39f875b0d6a1f1435283590c962e7c2ef8bc502f215040d4838b034e2f2408f821d0446001c67f8b628c97364c5e58d810c9635ea6c0c6b90f121c6c3818d8908da2f1409881790a82069c5e482231b011afe35f808c9b27364c6cac65717b1364e2a2846d0c92362e2fd865d17ad030602c8d8301021aec39f875b06b2) (ReplayFast.packedGroup 6 0x764594805502722e2402280790aaa321c1cc83a7179a035c2348bd90a660dc401787a50f121ae46bd40d780f231aa022cb2902722e2402a8111018215640ef81d9179e0d6429a839f008a0f24223804d01ae113c1c587550f861acc6bb8081029a34ea06bc0c10a6a0d6423e84db09b2178406b8bd91a7219543ac8d570ac5035e1ae80c10ab22aa42a982bd0c923274278860117ae0e04250865b07c22f4c2f9867d0cea285a022c0c1179e0e7c29a835919760e3c227838b0eb21e243d283e3008a009c0178d3b179a0d742238ccd06fe0fcc28380d717a501160608bcf0a6a0d641cf844f07161d543e186b30eae1f143a8817d155221f4040848301ba037c2678b63169231342388071011e0114210802487c70e3c65d8aa908ca117c62684a1072600bc69d8bcd088e0f8c6664393818214d41ac839f071e113c1c587550f861acc6bd438f81820e7c1ac847f084e111c1f88449179a2f5c32d802f06de317c69043718caa34f2130c6bb1a26157a0fec50901af17742af40c197a2035c2a3835f01820e640fe8393165107f65e880d70a8e0d7c0608399071e09840fe82b106e22f622a4c70509d61cfc3cd44b780ee31e221bc43b09410e3e6248b9e84c307f40bc805706e22f6429f81a90e0a1cfc3de80c107322f4406b8547086e0d7c1308077173e04e45c48d6717ae17dc327863d089e0e3a1b8cbd101ae151c1af8371018107f65e880d70a8e0d7c060839903fa2f1221bc0d717a2151c060839906be10dc1c9c06d072510de5e58b2901ae098403b8d6886e30e6431d426181ae03041cc8c9717a107f603c839281af2f440fe8b2903a62f3c06b81fd165201ac5e2854100ce2d8c0348b9f00a20d645e88bcb03561c1439f875b04c2150c2a28bd517b2100422a838c84c32f245e580d700a22f3c0fe8b2900d22e7c0358bc503561c1439f87b100ce2d8c111854117a2098428d856f17a61a6c20085770ba616e2130c0d703fa2ca40288bcf00d22e7c0358bc500ce2d8c111854101820e645e885730b9e0d3c131813b01b635120fec0d700a2002400c8bcf01820e645e88aa9073a2f3428f84f506fa0dfc5c484b7086e07f429785490a862f145ea81791792089409c81a7173e1bfc03787b916c61b2c06e8401018e022c5a483e30ae907f65e780c1073a2f3406b801900122f4428f839906fe10dc1be84b709ea2e240288aa90ae6173c0fe81c917922f142a08139173e01bc5b1822301ba35e437d87c30e2a09842ba83e307c234645a441fd81ae33fc03a81fc81af2f3c06b83708a271f0c36440d797a2074c06b437783fe144c1ec858e81af2ca45e880c1073a2f3427a8b8901ae15245e28bc902722e7c297805902f2150c5ea8225034e1bfc3dc86cb0a3e0e642fa80491692037c1bb815702c22d8c04580c486ef03041cc8bc916520e745e68bd10a3e035c2a48bc50a862f5427a8b890a8a2f6409c8b9f0bea0034297805902f208940d387050e7e1ef427b84f91552349c09782a3089e11841bb82e50bbe18b4660863c86ef002c1ae843f06ee0f542ba45f586ba2aa41be837f096e10dc2ba83e307c22d245e980df0ba61e1206bcb2917921cd43df8bc916521cd45e880c107320e745e6851f03922f142a085730b9e0d746c180590f0a00340248b4901ae2d8c1118d790116098c37e8d2f069a1f140ab81750d8a04bc2398cc907ae029a06bc00f001a002c5e285410b9e2f240b08d271a0604bc15182b717b2113c32587050df61cfc3e187bd0e2a035c10e826103fe2f4c2f1824303da14142fa863e8f0b15041ae805915520df41bf84b7086e15d41f183e116922f4c0ff878516c6088c6bc871b04c11e160b087850df61f0c38a809701ae087413045759ab215d425047858a8205e432581a705460874651473597a203041ce8bcd09ea1e145c4426382f2098a1b8c371179d13d628f873486e321945e2854100ca05e45e5835901820e645e88bc919fe2ca46b18d9309e613d428f851b179a2f4c6c78b63044636340d386fd0df61bfc3e287c30f721d4438a86cb1b2236241b88b8901e200fc0128089018e100434dcc5717a90dc628f8bcd0a0e1a6c01c83709b130f646c44d9582c204ba6c9c86519fe2ca45e28bcb17921504032817901820e645e88d8f16c6088c0d386fb0dfe1f0c3dc87150d9636346c885730a862f5420080c7011636226c7c86519fe2ca46b180c10732021c00589789b1b036c6c4c3bf169136165e68d7f8086021a6b1cb9f1796219467f8b2901820e646b14cff80fa0752432c0c117a2219428f8bcd073a072c594486597a22f2c06081cb16520e745e6813f17121cd62238cfe89cb1f4439a82f681832f4406084e500e62d8c0368b2900ee2e7c03c8bc500a200645e483b30a8e03746c286b90f121c0c6bc853f0c762f62272c0c117a213940e988649ad70fc46778bcc90cb2f440608bcf10ca2f142a08b291ad62f240378b6300a203746ca8d7982f235e26b5cb29173e360c09c8b8910ca2f3c5e28051179235ac6bdc0811aef037c6a14d6b8a820d6435d86b90e7e1e243ad87030716047432548718bf6190a34dc51f0a3a1a6c5e6486583921396272806716c601a45cf8bcb078e04ec5c488651792036c6a1486580d62f145e58069173e0aa40338b63179221e4443822305be2194438826b1a2d))) (q (ReplayFast.packedGroup 6 0x1d6239ec7b30ec51cee3d9875c8da71ecc36947218f821c8236cc7cb0db11b063e586c08d7b1f2c35e46bf8f961afa39cc7cb0ec11b6e3e886da81df1f44077408d8fa20232394c7d10e510c6e3d7831a8e6f1ebc3dd46c58f8a1b1220dc7c30835001e3e180068af31ea42bc44eb8f3613aa398c79909d5123e3c3848e8e0b1e0424746fb8f06123a36dc77d091d1b663bf848e88371dbc20d431b8e7a0c6a17bc73b05ed1b2639c82f68d831cdc17b40ef8db203ba35ec6db01dd023635e808c8d431b0404640078d42001a354c6a9000d0ede02f83b68c97019432542a186be0a82352c17b1a391a0e33686828d3f133466d469b86ba3332342c07719351a061ae8cc88c0f01dc64a43d58cde181a0f7c17f03dd0d861b083d4833705ec0cd437b86ba0dea1c0c35d070119fe33686808cfb19b433f44258cda19f21cac35f072909de0c0827686c70d8c21245c78cda1a121bec35d06f90de61ae8378872301e4634421b86ba329a060c3eb06f901161838303058d00c610d8bcf006201945e2805f16c601140608069072231ec271c12b035a034a1c8c04504362f3c018805f16c61ae406042cb8b9e170a10dc045076a0d7c02280c100d211ac1c841a98a6e05e436481a8818301145cf80c100d6138c5e5813b171234a45cf804507320ed41658063179d085e10b82fd0435138e02281c701832e7c5e2804500c200c40608537057a2f641588bc911ea1c1439f87a70caa011443c80c10aba175c1b88bd488cf01b404342cb808a00c40608879057a2f64299837117aa0b2c5e2845717910dc61da806d05c7153464342cb876a01b463b42bd876a0d7c23482ca806301140608bcf00620b8c1b8839b179a35245eb865f0ca20af45e54371979200c406083711ac110be2bd85aa86e321e41b88bcb05c600c40608bcf0a6a01140e3846d057e2f1422b846685c700c40608bcf008a1dc41718bc886ff055c0ba42e3973e0b8c5c4887902762f2c022837f038e2f12171cbc9008a00c45e780c10ee22e7c1718bc50ef20dfe5e780c10a6a0d6434d873f0e0a192c08e842e85c70dc41718bca86e30dc401842a58a6a0a946578d2080632f241bf80311711031629284e280631a7c1cc804501822f3c1cd8bcd008633945cf80ed018a03040228bcf0d3e0e6c5e68043073221e40ce81790a6a0d64043806716c6088c5f281a717a61bf429284e30f8a2d2435280311a650dfe06280c1179201145e7869f07362f34021835d073221e40bc85350ab2111c1bf84ed09de14945e985dd0aba1e743e186fb034e08741128bd50be6171a34fcbc9008a1a7c5cf8879018a05e40608bcf0a6a0d64690879d0f861bec3aa81a70716088c22786b916c51a7e43c80c501822f3c2adc1790a6a0d64690879d0f861bec3aa8d6d03510dbe1a28c46818b03045e78045178a01ac062839907363612062cbc506de0314171c1c7008903165e58bc917121de4022806b01822f3c29a83591a421e7c3ce87a10f461f143e187b90f5e1d443aa87d30e620e2c227855b17b2154c06287bf173e047408d888709aa0d3c34f82e30c8617ec5eb8aa9088e21f423c888517992aa630b816f11b9221e23e844710fa2f3401a8d428ab703045e7853506b21de4690879d0f861d541c5844f0f461ebc3988045007e01ac69c8b9f01e204cc15185e1069e0b8c13c810f0892156c5eb4885877e00d45a447bf81e21efa1b7c045178a071c5e5836f17911a760b080cc86df21e40608bcf1a420dbc3d084d50f721f4c1a785e10d3921e602280c10a1614345eb8d4917990dbe0608bcf0a6a0d640228d210f3e1e743e287c30ea21d541c5844f08fa120421383c1179a00e41b7477187361dc45e648658e7e1c12152c17906b21bec3aa81a9054a0e2a3dfc2c302651ef601f8ce48f6300fc3c2c06b010d1de602280c10a0e14346b547719a9235ca39ac067010d1b2e00580d08d37030429a87a70d35115e0bc82250bae33e2217c38b08571d643c483a78f4a0e262f0855e86db00e41ac879f0f3a1f143e187510eaa0db41b7838b071210bc21584c9079a123c1d384568d9333dc2b046b980d232f234dc0c50abd18ee2a8863a88cf119c5ea46498f961dc2022c045179117d61ab836e8bbf17542af45b982f206a2288c1790a6e14422c7c329061915d60bc83b7045a35d2233cd6f0181119606c808087e305e46a843e39a960b221d3c7790f821e021c7c5371af10dc633080c0857701cc63642358a1a14c42eb855e837f037c04041638a16054e32d8d20818b17840604045818215640ec8045173e01d4062835f0aaa32ca062c0c10ab2077c0228b9f03b201d40be8b2915522f3c1ac8535073e01641b883c906ba0314227838b0eaa1f0c359838f171203c40268d77004a020469d815301263562062c05901820e7c15d807502fa2aa4099813101e203dc0ab8b89071e1aec359816302c21cfc3e18b630eb61b2406e83b717aa153c0df821d046a0314186808b029e2d221c9c20d06190dc602c80c1073e14d41ac82bb00ea05f41b8844f07161d543e186b3071e2e24078846700b22aa465d8d59189a0e4c0138d3b012600921c7c05901820e7c15d8075155200ac04080dd01be2d8c5a48161194a31cc65f8239029e0c321b8c13102c22d8c06e8885110e21e431b82bd9ae22f62022c0c10ab2) (q (ReplayFast.packedGroup 6 0x2e6c1c48c290a7210040e4877d17d5139e3d68b5907321ec460e8c2f09be120c2248c3b0a2a31dc27347b18a26147c02681cf06fa2f6c1eb81f901511eb60d48c29071216f60a68b9a8a27001c5a1802d09cf073c5ed43af800e2d0c1d7802f0056307427a8b9a875f144c5ac80071686300c06e8c39044e014c5e686b319ce1eb42de8c29075e176427345bd83520eda2ddc53b0ec5139e2dd84e70b790ebe5e583af185d144e0038b431806037461c822700a600a40458bcd0d66144c063840117961ec46174bcd800e2d0c040813d027e2f0c5cd84b709ea30a41ce8c1c9797001c5a18c39080204f46148bc300ee325a5e4cc2f0543151c15047b1875e30a20d4c007168606a41ce804918391cce26f84148d3b01bc34e46cb82c22f0a1c6c16100de341a019c03317850a861d782a08713001c5a18139096e2f0a13ecc99185d06a60038b4307320e745eb403382722e6a003c007006630a403683b5077d00ce0d48c0f006614d413e40338352303c019827d83a630d2019c007007a06a46078c030066004c035806717d62e0c1c786fd194230bc1e281cd17b609f41cd8c1d07d60dec05a844703e22e6c01b875884fb300c5e5803300d62fac0338b83071e17243ce83888067001c01e8bc9010d001e0d48c0f18062d6413e8bc3039a074c0e38bdb186a2fac0fc80330a6e01843ac86f30b9235e45c18067071a0e641da800718510e360d48c0f038e2fac601827d178601840e98c350a6e07345ed8b59006607e43ac86f30b9235e45c18067034e0874365808684fb2d640d48c0f180607340e981c717b630d45f5850f0a6e31dc37985c9071e2e0c61783c50e66098e3428c28835330bc0d483c704fa300c3d88beb09be317c64a85cf069e098c5c18067193230a403281a70dfe1c6412f8bd516b207e463c4263980606a464a834f0b9e2f3461c87b117d6137c62f83c704fa01746bc82630e06036c3a88b59077e1204036844f185210041c64c9589be06a41e38414979b137c0d483c71799317e1e38c03044a30e45e6c5e708291ec60e581a88f0b33a462f855e835306a43308c3484fb09f461a85310a6a30e41b88c2884fb09f40e58bea84fb0f1c3d841a98f0a2fac0d48c35078e09f43d8c541179909f63d8827c98ef00cc0fc81888f6331dc5ed85170a321ec263bc1a903a230d213ec1a9186a1e145f5827d1786144437e8ca118ee31e60e88bda98ef06a461a8c79183a352427a8c3b173609fc63b4c79980600ec63d8189173607e45f2c14d16b109f60d48c3518061e145f584b7185201945f28b831af21bf46508c79183a07445ed8c7b00762e6c0c5803f01e209f263dc03904f6062a63cc1a9186a352427a8c3b1736074413f8bdb18ef00dc0c54be5835230d425b8c29078e1e145f5873380ca01a460180870016009c020803d17b62d640fc81890e661bca288c061055216e20d4cc030f0a2fac29b81a9185201b41da8be5179615743ce85c90a2201845e18bcf88d61ea25e5c50d0a161ec660e8d491875144629b81a7044a2f3a0d4c78517d614dc6018065035230746a483c11876142c28882a58b921e742f0855c83531e145f580650a6e2c4c58a850d073634840d482a917860db403482a501e22e6a3c2cbc90f091dce3b987048f0b070c5ed878504f61ec45cd4785839630d43c28043008230745ed850d00d631e45e58c77185131e601d839b031632a46904bcb87320ed41e08c29183a348401d8bcb0f3d31ae650879f0abd31a6032854107e131262868c1c988f07246074be58bae2f3a5ecc3eb185d2f5e6178c1d0a3e03025eac067077d2f4e020808697a3354c1c545119afe14440348bc2979f0b8c61c4bcd985201b464b4bcb9942062a5e4c3c5185d09f613c827d187611240874bc58036043a1fdc03d07ef0f14043425d8e560ad208fc3f709260fea044c5c9173e192c00d825c800f1504032817906b217246738b9f0c960e2c044811f000d2e7e2a080650e67172439981a6971308f45b1c54f18e9110e211860301f910de22184369693154c1618c9c9653083443cc57f10f12aa61358298954b07b4282437f869a0dfa443c44b0701221629a850d1aa921f62c18879812207ba3c0c54b0f011f5664681548fa712cc21247d180d234523e5c54d18d91f1603085108f87142c32f85608f8319842b147bf8a2a17d23ddc11d07151ee617c82cc8f67196c2ae477d84461df22b2c79d0ac7159427085628f5f112c3ca47a980da32223bcc6590ef11e9e1e9809a8f430c1c166479b8d521c0a1c7c05d071d1e6629b81a68f2314342af47898faa192a3c3c50b0cbe15923c1c52506f91e0662c86428eff315c671477d818e34b40d343958a8e0e523bcc5371a61115e29b84568aeb14e42ba477580de32923b8c06f19611dbe0378c7a81830d74060476580ea1efa2e9c053071d0dde2e983768ec7015c6bc476180ca2a923aec3591a7106ae03281aa8eb305dc662474d8cda337a0acc14702b1057e0a3815e8cf3199c33c418782ee061a0c5c17703150da61ab836886d70d5c1b5415d828e05720adc14702b5068e0bc81a287170d641c541a782f2069a0d2c17903490e361ac838c8de31d3437846e58e9a1b9236bc74d0dad1a863c886a08eab1e443ba473f8f221d92371c7910dc51aee39f86ba8d531e2435447518f12) (ReplayFast.packedGroup 6 0xb661a80a7000e060c287827d185200b403881db014e01bc5e1807117d6001c5a1839f00b2156c09c8b9b1ace196c61d42e38a2e2e6a016c007168630d413e8c29073e01641718b59180600b406f86f508c90b8e0038183014e00cc04781d9047a034213ec033014e08ac1d68c2e845701cc171418b88621efa053c18b000e2d0c5c18053014e3074017822b01021acc2e483a717d6137413e818b000e2d0c5c18053014e3074017822b01021ad46508389074e2fac2708537186a073c5ed8c0318ee2f9213ec3a717d60f9c2dd85410a6e30a461a807704f916ee0c5800716862e0c02980a7183a00bc11580810d6617241d38beb09bb35e460143e787ce303a1d7c4ff0c5908ae1158b828317001c5a180a7183a0e8461a8c2f0066179c1cc8732814f0e241d38beb000e2d0c5c1805316262c540538b5909ea111c61a84dd17b600b40c5822b01020e645ec869a8457001c1d78b428317143c016853700a61ad43598ca10b921d640c585d30f3216e41338315045208ac2728707040d13761c48447014e2d645ec845c889730ec14b844b04f7066c0598380814f09ec61a8389009a13741d38beb0a6e001c5a18b8301b2022c223837b07ae029c37e87631805029e0038b4300521b14053427b89ea0e220c3c27b030d0e265cd8389186a16ec601436b8a5a0daa2efc46b18d916ee1d38beb000e2d0c0158b8300a600cc06e838f0e0634dc0408139073e2f0c6178c290a9a181a1c4c007168600ac1d38beb1706014c0198543071230a42a08c0301ba35e43818d3701020e746178c1d0bce18c21d3c3a7186a311c0038b43180616ec5ed802d074e30d45c1805301ba2f3435a8ca1027e2e6c27a8c1d029a146463b8b588b770e9c0e28c348a630c341eec5ff04ed0e9e019854f074e30a403c83fd185d0e9e0038b430b7630741d3802d00522f6c5ac8bd90a610e9e61783b9074e141c287850b17b60f7461d43a7800e2d0c1cf85351706014c60180dd010234dc1d345bb8a6a001c5a1839f18062e0c06e8053005e020469b87a50b0717843c84531843613761dc8c2e88cb143c63b445d8a5a013c1c0443f8b0607ba1f3cbc3000e04f45a142638b9e1f020d4c0f506c5045627f84ef0c5900ce0198b5904c630e40d48c35022a2f6c601850f0a62175c6358c7682ef00a40298464822b30e40d48c350baa045469b87a507ce30ba08ac1151786001c5a1817700ae01645f58c29185e1554303417784c6001c5a1803316b200a40bb411584c6001c5a1803316b200a402a811502ef020406f8c02822b30bc69b87a5022a2f6c1f385cf02ed0f9e1318c39035230d4298855f0f22141c2858c1d18760ee41eec44506d7013c67a41778d6a1db426f81a9186a10540bb83b9189105de1318007168600cc5ac802902ed04560038b4304c600cc5ac8c39035230d4298850f185e0dac61481150bbd05de209841507ae0ee46748c1c822b0d640bb805500521e7c3ce87a51942339c69b87590716020408a809f0d4d0986130808086d706a461a850f04c6001c5a1803316b200a461c8531075a0f741b58c1d09be105420885cf07ae1e121eec1a9186a143c0038b4300aa098c0198b59005230e4298843f0101098e13183dd1785098e0d48c35000e2d0c617839f04c50f761cc81a9186a001c5a18c2f073e30a41d08c1d162e04e45cd844709be1a6c23d83dd07ce0fae231845d09410dae0038b43162e03645c1807309be322426e841108c611741ee84a0806706a461a800716860dac1cc839f074230bc6148c1d00920fac1dd837b09da111c3038032887f34dc3d285de87fb0eb4643436b887e001c5a185bb1706014c1b583af01010dae1b58c29187206a461a85311a6e1e9460185d70f22157c60e850707f916ee0a68b9b06d630a40398d070a2f001c5a181390d95139e1168798887f0dac6148007168600b40178bdb183a14b41fecc2f07770e9406043af81ba300a1b6c52d077203021b5c36b183a30bc1dc84df07d610421b5c14d173606a461a850d000e2d0c02c8c390a622c4c58a813906da177a0d4cc2f078606a2150c06f12f106a60038b4318060ff461780df16b20eec60e802f075e0a8461481a9187214e402c843f17d608940d386fd0e061db43a8838b089e139c1eb836b084e137c23d44e789be104221fc00716860eec60e802f054230a40d4808f00e207145ed8519087e1be43a98ce907ae033c0b78410887f14640a68b9b18f6311a1ddc51f077603021fec3af000e2d0c2738c2907fa0e640d4839d183a30bc27a8b9b000e2d0c09c8bc302c2137c2418175087e0c840aa43fd9872139c6148539000e2d0c02c8c0307fa307428f851717d608940d38c2f0e060eec69b80c1010200a45ac451787fa30742738c29000e2d0c02c81c5185e147c1dd80c116b2300c0038b4317b600b404086b5194207e463b81870a2e072461d8c0f04f62e6c1ffc04d0f5d030602480c087fb30e42738c290a72001c5a1805918062c4c58a802f19e602041fe83ff0d6a1acc3b68ca10b92339c1f8838b17d607145ed851918ee17d467484ab083214561ed873d0df5139e5e483ae87e314ec1f843af980630e40038b4317060ebc60784e70b9216ec0e48bea8a27113c63644e7875e303c28980071686300c06e805318721acc36186f301021eb45ac808b09ce)))) (q (q (ReplayFast.packedGroup 6 0x2cc433a8b2e9b0733144d7832506a935fe2b4850496d3046416d8b690eea2e9a6b6c18d064a00fc01e8d6c9af715143224d79801603323d6c6490f5935de03481329aeb00f41094c4f853205346274d0b80d6342a5b1c06b16c535ce01f829e8333167c0cc4d71815e084a662ccc5142935be08c82b4938b01f403f81d90ae227126b6cc4f060e0a6267fc4bb19fd35ae05e84cd192935a603f89c69acf0ca46a949df813a02940aa84bf13bd358e2d282169ac3344c05e80329ab3328c385c70b0f090abe2d182f482bf310405d82af0916057a6abcc4d199d355634a8a0e9aa716843414d51866e344a387c67103d20c32157c14718821c3c15784e48e9302cc3a44d45867a057a622c0cb1889082608482089a87075c03581de99c702ec19e8ce29a7b189c14e4d3b820a04240124d39899a337208fc373023d33e6257858d19f134ce2bd8214954b0c1c17e8aa4988b03240124987930e046c45e426d84da0092137c325188a314c13785048df71a7c19e86fa855f08bc15781588e9312fc0aa46af8d5e1d22552cc53154a0c32698c25104ae23ca697c5710bd534b62b885f29a5306340ec4d1d98860d4268cc0490701345e00d81328c0318042824d13817a13340af4287850e0c3267fc10d02a933e6052869a998316346604cf3814a0392671c4cb02bd337e19580b30431336e05d811902b133560c181d6999b2854664c9af198b1a2c5094cc1814a081a386c73f0e1932fe65985ea997b06340ef4199864a066465dc1e5042932ce2df85c10a0909ee19e827a980714dc6014cb1894a10d20f9c31503e522161cd88848f9b14a43e64c3b8a1630ea5c1c4cb1705061e01b818698ef01bc6ca44e780ae139a20dc05d1af103be0a480ee86b70d6c20d45798cd615e235ec1490d791a860a586a0811b052c04646bf82961afa053c065014d062e01c818a8d8b0c643624b4988da2d2231dc35f0c751d76031875c851b149c63b40f3851a03ca443c529110d1ebe26087ae8d4b013c3524caf843603141094ca78366019c0ec4ca5835a345a651c31104ae0d423e6c379097e1f3264ec1af03ae07542f180670489326e64c85050cde09bc6224c998362170462d4c9799aa057264ac15f004e039a647c4cb0236057213ec34504f931fe1e684ab091d31ee2d4868298f313540ba4c77808e08440cd43ef87c20fbc2504c6b899a31fc0ad40f381e60f723ccc0570f31221e026888698bf01a465648c1823604744604c4988d2191a623c57b17c930ee29986510ac130e61f485aa8aeb152c2e6451980ca15d20c4c03b0a32062261ac2b1124930be0388d068f77172467387bb0c9530a62868ce897ab08742e643a5874a2f5260ec3a518270fa410d487790ee1d8a607c0570101300e284855e97d722645e4c8830d2e227a385c70b0e8d0ef62928043077a2f2259dc04b16752f962a685c2854f14941534bdb89fe16c2153c3e9054d2f6602c838a97af15ec67d4bd58a4a2f225e6c4df09052f2e29283b917930fa41be4bc389ee16c2054c08b01b602a2130c0590bba14241cf853504c12e6e1ec83a119d11eae2a683fc8ea71eac3a98ce8971315c41e4487790ee02025c1c11b02b51d3625c83290e99164e2c9859d0a092d660bf817d04812d0e091812900492cee14b8248962f07ac1234b15894e1a6a589c59b0b2214124bcc61f0c4614123e7c4c313551e4e27c84ed0c591b5e36b87928f9b14a41ff8cf5041302c40aa420584120bbc10247c198262cec1ce8c1e854f179415347bf835a09123d8c57d06c11ebe197867e8f5b106421a42e3895e0b8c36242f589820bd23c2c31104961e12124c52b03350916124830304891e160f182068efb06b4164443183c210c2399c73d0dd91cc634489d28e57108407e4713864631921d7c523075e16ba37dc6ef04611be6360872b05651bbe37787128deb1f3414146f38a56149c2e346cb83c6093c10346c58b1a12bc33c42f5865e31920f9c2f503e60a0a361c2f105091a6e1e683da8c631aa439846158b3e1654282455b865a156a2e9c18d053116f635684068b77149467a458f896619fa2adc4b309c5145e1e6840689c7168c63244e18a96190a26ec303042910e621c84a08897047415a4431833a090a1c4c36109410b8e3e7873d07b509f60d6824084f7029405d824d02be00ce07280278da61bb2003c033004e001c61785e70e65029e2a081a6805b18b4313826b0b1d009e00383c3185d001e0538033000e2d0c013805100aa015c02c8bc317d630a42a7823d0722138c6364027804e09f46144027800e2d0c1c48027005e00ac0148c1d17362d640168c350a6a001c5a1839f0712009c0178c1d00562e6c0148b5908620e2c3ce85c905c500b60168bdb0a5a001c5a18c35073e14d413d4431805a2f6c2968007168630d41cf85350ea21e9413dc4310522111c13d4431805a2f6c2968c35181e1f0c2254389800e2d0c61a839f0a6a0e2435985c919ce0b8c1c543e780e22e221d3c449191d04de0b0806f026d0b8e227802d17b6029c0038b43074e0f9c5e182e30382303c09f861517350b8e0538beb0c960a8c0988cad05c50f9e0038b43027a0474607864b03822faa1d3c0a700e201bc5f58bc3023a192a1c4c0a7000e2d0c0408c0301be2d641c4806f178604e42de4389814e023c06785170b79) (q (ReplayFast.packedGroup 6 0x5d2051cb3b03b5027e17a87af065e13043368673020a027c2cc8da10146148c1a081e518a620ec18685ff01e614140aa81b1051a316c120854311f9028e0828d81131e25ac4c68a0f128a23a405d81191b561bb437586d30dc236d404e815501fe050204fc7af0c120bd419784c1020a36b404f834106aa0b3c051890b12d6283c474898f062a099c08c815f13f2040c0a0818597560a120afc8430b2e19b41978c530c12130408286210362057c0f0830d048203cc1ee8155002a341a0afc10512d6263c13388e90676051c18a815f02aa03fc142871d188213942458cdc82bf263c474833b04b202746b089ea8147148c2d7857b03da049c12380f307ba05540068d0c813f36b417a85870f5e18244c78d81020a242c4b5883d1082283c4a288e9131a096418a81e304ce051c05d8cdb02be1ba437687070e3a1b0438886cb04060a14334866b045e028c04f81850202067a6e9c6e90e3e0a125e2c00b178937460b689ae9b6f07041094909803a005c484483b907636dc6e7c32d0619373607c84a09b97064410b4d7f8ade35fa6e4c2130af6149c2d54dc7812e0d826e2c01b002a03426e1c2d3056927de30989f69b8317fc3144dbf8c0a108413b428384ce0a0a47ec21311fa07626dec1ad068a316a6ddc42307a936e63378275061936de281802304ed36d612a80e498f70cb463d4db382f605f40eb4db189de17326d7c31f1b4136b61918da08f370d643cd43338666263a6d4c40b1a5909260eb824903b9368e191867e9b430cfc6cec2e706a9363e2a385048e4312e431646c98e421b226c0cda312891e6e032879b014d349e693827c9ad316cc2c385ea9ab30cec3948c41056605640ce80b7048134c605e8b829a4f0c1c652477d8666328a04ac237012909260208248808b06b4022877d02c209f266ac285028a2eae3718724931b0b4c16f898c90730cdc1a846238582090208fc40b023d08164c78a130c6e281a084c54f0b8504165d58205021220e40ba8d230f5e188c30f832905ea354c42183290cda0d2462984c1162632cc0d88569020a09140aa8d351a1a064c0ec483985d220e2669cd0700e6019c1e44cc9809a0a6262ec013001202d2617c3290c4a12e42e345658b920e642b24b699a4e339233aca410cea28f25acc1eb015a1e9a4c3c33306a1238e29185b0821333341748108837b261c08e811911c5042641c8ccc820b277c0848105188a2c5c12281bd0049277e0bf817d048527761238c2f048524260678b5891fb019c68345ad8a4e16b243cc1b10489049e3388d808243049c09080249073081418e8c6e887f0cec6894095812a10fa102c8fd02ea20e45d583290cda0814484826b068e21e41864929965a2dac06c8b4c90f3130419482f50f5e21e46c74909928a36846d188fd107213041948205059e0bd43d78587052a055404e8d59135d23f61748204841312fc19382089073285441c816d199120e610282e902e9112e31b844a902b1bac37081408e671ccc34d4785853214ac14e420597560814193881505ea161c4d789451216284c19a82e119461d0c3848785014a27846a98d54902b081466646fb9a6223f4494423183c61bea102c16d11d22eac4a28205121208c43d7861f05ea148c260874d0cda0c9c0b6881518a620e4135802d10f215fc0f781550026007c28281b51b0a0b1c3208d149073367450980bb1b56263c37686eb02320b6c36986e1028203fc0aa8817813a039240ac0bb067e284c5b4898e840b0c9c0b6894504621ebc30f8bab1aa6242c1aa88e9067e078c1268d9d05ea02ec6d586e90dda1c24388822f033a02ec126858710722da440b8815040a25f241cc587107220dc4ee8205962602942b48cd5040908c611886c599a62852118c16d11d208c42c38da10d8a0c9c62e835506020cc419f829b030625140f18dab0dd21c241018319142908c60b688e9064e05b46d089df128a078c6ce80bb06aa0cfc6d586ed0da61c4411885b30bd615c46b480e693bf09344a246c582da1b1447449c583ae077c0358c748d8b251405d8da91b42078c62e832702da367404e8bab06aa0cfc6d586ed0e2208bc0ce86c50da6277c0738b3b13891b1605d8d9d03c636ac3768711045e067430483190d8a057c25f86cd02aa2cec0ea807d01cd36ae66d898e98bb31744a24da9928a0c9c0b68355067e28545d5890b063223a45d58d9d1216078c12680bb02be1b3407246c58d8a278262ecbab049a242a39fc73f07b523f6128824d11f918c62938c5c834304ac6c2419f8342067c3184da780de04b26d2c4d302d5348e6aa89ae8d8b0c643628d231981368e19c898e8df716d437d415f82be263a6d0cbab1215367e2a986449213095412689089b3b0cf44744d9b8a4614742f44d438156350c0124bab9b362eac6aacd551425366e62789ae97570abc5d54d99817e03926cbc3db091a10d26cac419192f132c64b4d93867632526c8c06700d60902627c32505d20d540c682e9064a0c041818c4e89bb168c26e8354872719b419284c10f5e0bd414a8289072605526c7c29502a933161c0845d0092084a280c4fb0a02170a5d6cbad0dd52eae66289af17560d4c5d5830306020c940c68c4e9b1b02f40734d8987362ce26c2c26b0589360e03f8142975b1b840a14bab998a26bc1748d8296632eb433a8baa965f) (ReplayFast.packedGroup 6 0x152c1d28aaf1852152c1d28aaf1562017c53180690ce219bc0bd81611a0e033c2e18a4b003e32cc1ec8527156d0ec6558805f193e298a131c1c3039a00e404485c904c60ec435c8ab100be298a35cc38f00ca29b21d8c309060a0ec22a4cad300ca2ab2131c2630a270c2418281c3039a0ec6163876e84c7098c0e181cd007202242e4804107620e3c53b82ab14d10ec655983b119c9098e184830503860734163803901121724338830b04c609042898549071e08941d58a728a9319c4531822707562ae2289c1a50a262462131c309060a070c0e682c7007217241858263034a1dd4121822b0a270ec455943ab8a9a1732131c21d06120c140e181cd058e1dd2044c5c915562afc3e28a8f01122b3c155864b15860ed45e740898b922afc3e28a8f0b920af42368ac3014e192c10e82a31aba2b2c28c808914cd00e60e681c303a219b43a7879d04c62b1c5558abf0a6e1f0c566852b07562b3c6a48ac10e4e143421385f5089200e453e43ab8a6e1f0c56686590ac214346a48ac084c71e740e681c303a201040fe8ab504c62bcc1d5876115362bf41e28ce4875707440e181cd0f3a07f455a826315e61504032817b161a0eac0d387030ea21d4c22786b90a96144c2a446b9956a2b5c18583050612090c584851914e22bf40698161058a2a6c15483c512311526338866f060a0c243268505058a2b5c18582ff060a0d541a788030d720902289c1d1038607343ce81fd156a098c579854100ca0eac0d387030ea21d4c2278b0d0cde103627686428757074458681c3156a19c410e82250aea2c221d2c6710cde05ec1ae852d0a09098e0e88263057a2c32131c1d1038607341318ae506ae0d7c55a8ad70ce219bc182830902f618cc29f82ab058e0e9428285070a4e14ac5838b0b0ca617dc1d58b0917aa2ad4155853f00da069438087370a2618f21d5c2250aee15221d2cab505560c2c182854d04862c2411283b51231098e1af8ab515ae19c4185849f0cde12641828495061205ec29683ab0d96141458682c70a9a0aac1218b09044a24620fec0410ce2127c3378499092a05ec131835f081a14b436585050a5e153449981fd0f860e9432c8d4916390e966638b0f074a2c02206c671081a2ab45688537046a1e4456d85cf17c910361af8671093e19bc24c849502f6103436585050a5e15343bc8ae915da196466347798a1a08d42b08659163514ee587823515cd1036293852b059614dc55b8abb0bba1e1a165c1fd0f862c42131c0410ce2103429d85c504c608746fb8779155e37cc3c8854b05951de63bc858315c11de63378065014e1c0c3a88753089e160c2f0877909c22bb26fbc5c50b062b42131c5c504c62b446fb87908b8b14d429b8ab084c719c46fc854b04c617126fccdf90b062bb26fcc6590ac637de2e780d49be72ac45578abd0cb233f229dc0410ce219bc0bd835d0a5a1414297854b0a7624ce56f8d4918762b7229dc1fd0f860f046a4837d16220fa4581440d86160c14121840d15a62ac457b853b046a1f0c5708d4915f1103629a840d15b61f0c58c89331a922ba2499c66119f9103629a8cc70bae08d42af85070a1610343308ad0881b175c6f98065044a0fc438187510ea6113c1e08d4906fa24cc581840d090137d656c83bd15a937ce6a48aba9be3339c2e4838f15720edc5584def95e62b941ce8a3a9bdb14342858aea8b97172c0c44deb9a7e0e3a67ec50d0736348238dc5430a9e0762311c3070c4508c606182308d8f046466e82d3102902a620d80a90d8e1bfa063c065044a0fc438d825e8117022c11680c6837f00a40df47538a8233f21bbc3d9006a1d4c1bb4de9896a05526f3c3231aa536ee13a8dba811301bc0444de5867624926dac51f1b69378e26384c311cd37865fb8b2d073a2fe26efc4c710b5377619b8c8e9bb701d468a4d458176351258fc92901ba036c58f4dd98aaa141268cc3f31a31375e18082f90535375605282e29ba3006c00680b49b6305ec6d84cff864e33fa6dac04919e936c60bf821496af149c2d841fb83f607e45ab4dab8ad231d26a7c5231a9e16c269ec51f19e90a7e0c9804d053d2f6e19e89248ff313c45ed47db82f634f23ecc7f90fb6092c3ec47f984ae09443fc4bc389da2f0a6d3c13101f911060058009019910e622084389a7b05f40ea4d198a4a3462147c6e702b90a1e147828684db0c9c629826d0619345e27c84ed0c4d098601480df04c11e163c28d3c8b1b004c68b42e38b1a0c641714229867a051c1144d9d867a323a6c0c4b90c4219fa6bcc11b102a323a114cc410e5213940ac822905652eb608d8bac93ef0c846ce49698982355a101c33b040518a62958628908321044fb8968908318444204d7185ce0ba413b4d6f8a0a00440cd4d5b80ce35e40434d598a4e066a6aacb7f16de0aac5b34ced931a369a5afc2d316bd336e0c78d70941f002c00480ce931b006c00a80cc8c03313430084a08e930cac3a449658232356247ec07518e51b3605d8c9481cf1b3407348418c1e259204fcd55013d20f618782848a9305e42a481a490770124686471d98ba0efa383c21f05651b2e2a88cec8d8b0104672467989da36c2101c6eb0e5a080a335c33b131d19a60f183150d81122e2d28cde8407099c1698d6e833f01f40a1415f862e19e2079c4f91ab5027e3628dd1013e))) (q (ReplayFast.packedGroup 6 0x22c538816103fb32e463b40d9800202041cc8def027e0a92045c05701b2100404541ab96122bcc00081ab14e214641cc8def01822bf20d5c04702f601bc0478025024232e20d3c47b02962ad4288830506120b1c0fe8b0c8297144400083050612069c2b485450ad60b1c0a582ff060a0d544e8897b0cda0b644cc86871335052e0bd8521029606ac1b58309060a0b1c17f835509ea111414e82630cae07f45558a7b15760d3c13f895c84c72b3c5448b1d069e09fc32e895c83570c2418282c7035607f413141a782f614840a583bd0a2200e4338866f060a0c241d285050a262ac431e82c7034e2bea31ec66f0d71144e31e839d0a2619b442588510d0e2152354c7890ea518f6337863d0d722bb231ec63d155d0ef623d8511007200040bd8a3b0a421aa45178a3106160c1418485450a860b1c5218243077a28fa354c6710cde14143548a430d7311b432146a9945e18f618283090c660aac163881c829719c4337835f1b1d05260a4814b144205e43544627805200ac52345c58a5a19bc33684450c5e0a5c09f8a888b6f04fc54045498a8e0772288c51115a20e9423d8ad70ad215142b58543157e2b7c1b58adb088a2b742ec864f1431144600081dd000228cc2888ad3073a2ab4185830502f6148455f85490ad6150c1218adb044a24d22a4cabf155a19c4185866f060a14142a4824315b6089440545498a02144e2b8882a8a2319c4337817b06be11ec56b85211b1d11ee000855903b9106e29b80570f761e721fbc0290a122e6a1e1c13d15390e5e09e8a9a857b0e7c1d08ae0854b0dac2238a8480bb14242e8855c80730c2418282c500020c2c24c849d03ba00e402e85430a8e090c23882a515be2af45678aa316360aa41cb42a5860a0c2416282a5057a0c2c182824315862ac457b83bd85560e5e1128924857b0c2c1828243072e2a2c15682bc872f0aac1cb8a9f124a0894547439785560af622a898a854b0c2c182824306120b1455f8aad15222b4c56d82b108aa0ef20fec2ab0cae265202ec17b06120c14162800103ba148401c86710cde0e9428281dd06be0c2418282c500ba20ac0d581fd04c7290c57d839d15d907f640e82ab05622a420d5ca2f15620e74557405d86be0c2418282c505fe0e641e1805d06aa06ac5558a8b157a0d3c156881083572c140d3c2ab103901765568a9115a61d8456f40398cde35ea000c1c3039a000401c805d034e0e6402082ff06120af41cb852d074a0dac6a48447053a066c0d58ad307ee2a520d5c2bd072e111c6a4839906160bfc0fe81ab054a37d456a858704c50a9632f8a8702762a820d5c54b03562afc53e813b151d06ae2e282a503562ab456d854907e106ae0d58a8b027629ea0d5c06503562a3c1f88a9e872f0c2418282c5072e0e6c5498aaf15a20aa420d8ac1155e0c2c337830518aa090c57482251245106e337866d0cbe191457584ed0c4e04ec2248a7e872f17141848305058a19bc3368ad315862ac454a8ae10f8a14342e4879d02762a042f0855d0cbe191457c84ed0892189a0d3c05d007200041cc81cd0386126424e81a70b8a11c420d83970a2211ec5698ac315622a5457086590f8a1434152447b87320e6c5498aaf15a21f1415484550cb2137c380813b08f61cdc53f863d089217dc575451195f60e6c576441b80820bfc184852d06d60df46a48447053a1d240cd43f782762a021dec225123d0ec62f083ab921a251c12589b0872f2bc41cd8ae284c7030410c41fd8a12142c6f68b03077a2c4201cc0010072074456381cd15ae0d3c0e881c3156a073456b8a9b05520c14185804100020e6418482c50e6a09045638a7104460bfc1aa8916834f0004036839917a5022633883aa80bb000401cc3990d8900060e880010072017457940398002074401c85c9039a2b5c0e18ab5158e022454d8ce700ca1504053864b0ea60fc420d821d05461ae42278d5d1611017600081d1007217240e68ad703862ad45638089153619bc0d38a710446017420d81a30b6e14bc15187871619069e0e881c3039a000456380390b922b5c55a808915360e5c28940898ce2018428882a907e214bc0d18bd51611000601c8ce70b9207340e183050612022400082c503fa0e3c29b81a7152229841318aa30556192c0d28a95044a0ed41158a9e84c70af454a8065014e1d4c1f8821d089e357454f41a78a6e19c403085111a82069c1f88adb15be08742ba41fd83860c2418281cd00020b1401c808919ce01043378a8b03fa171455880630eba0e2c55e844f0c9a152c6f88a6300ce0fdc55941fd808201b41da80868003070c0e68039011207f43cf876d000214bc29b82630b8900060e181cd007202242e4866f00020ec41c781a70b72087415186b90ef215443c3c46f0c991de667385c907e216e415181a7043a0e3c24f866f0932125424e87790c9a152c3ba8caa8ef3113c1c5877514d91ae615181cd0d721dd453446b9807217242db877514ed0ec60e186c5078a2aca131c309060a070c0e682bd058e0d7c338866f02f60e942828aaf0a562aec0c58a7b08d6317a000c263057a098c0e181cd007202242e486710002019435c83b10ef208942ba8af68ef30694151877487630c2c3378305043a090c0d2854b054611b43264001838607341318001007202240fe879f0eda0c2c18283b10486) (q (ReplayFast.packedGroup 6 0xf5c29382110b6103be6f680ef074207d42138bcc81df37b45608ae115d60b1c57485d70f65023602b80a90072073c046839907420e7c0d18177032606540c682e901de2b0457083f1029103be02b80ef0142094a077cac5071e0fc4077425386ba14dc02b85b905461e6410e866f02f62f2c1b6805d07e2087c1638c5515f22bec57a8a530ca207fc06f885e843f19c424f8499092a2c6457b85eb0d960ec43288b1a80bb14dc0bc8671093e126424a8ac3159a2b2436582c7159e2b2c2f585f70ca2174402e8577108e30f20bbc1771582044c5624177871e0fc4077811315c205261638ae8822703ac35240ef96022bc41158a6e81d7013c18582ff05490286284850b16222c0c60e8af8811b00e4337866d05b2015c01c80a902ee02841f8838f0a6e16e41518799043a03ac077808d163229d40448af90eea106c55040ef80ae00e4054817701421e9469b81bf0f3a0fc41c78799043a2ba45358a51011e03bc6a08a9300de02245cf8ae081df2ba4338857515d9023602b8039015205dc05080eb0f4a34dc0df879f0eda1e8c6f68799043e0e3c29b85b9067205e4167866506ae00bc61481f5031610a4607814904a20934046879704d217dc305860d01de0f4435381130d7a0972077c38d06360bda046c039015205dc05080eb0f4a34dc017879f0eda015c6f681f5085210b40c58c2906ae196c0df8d090f32087c1f8838f0a6e16e40bc82cf09d20f3c129838d0b121cbc30d8267056a35040a086dd011a03bc35342b581521e6401c81770142087c167853700ae16e419c87a51a6e00bc1338357037e1e7c1f8838f02f20ad4089841b0d4e1afc3b584050cda27ba1c6c6e30d42050408986a684a70f3c39f857881d737b402b83f10a6e16e41518799043a157c2b085cf071a30ec1de802f0f3209541298c0f0d6a1db407581f4877b19bc5768c5515d10e3606a8b1881d719b4309860f13760ba44b840a18a6e015c2dc82a302f22b040d18acd014230ec5678c4902c62b0a050c50d005e0d5c3cf87a50eda34dc61481f5031602042138a7d00960a4408780eb0d4e02840a68a4c834719bc33682d882ef02a401c8671093e19bc24c84950cda05ec1ae852d034605dc1c686cb159e30ec16c8acc871b05dc5618163159a069e296866f0cda0a4c222862e82ef0e9429b80570b720a8c3ce87a51a6e0e34565854d0a962b0c5678d41151e069c5338177158a0db4526438d89ce299c3ce8ce70a5a0d7429b80570b720a8c3cc821d0ce2127c24c849502f61dd45478d41023a2b3c5ec86cb1585068e02b83f103462c040d180a9074a1e6410e853700ae16e401c854b071a0ef40df8b0508de09fc61d847b09d72bfc1468a5488f714b4338866d052606345888a5b07e616c2237c0a9007214dc02b85b9071e068c1d2854b071a1e6410e83bd160a35040df82a30f3a339c3a9844f0c6e0354237818d05d2244412589b888df00e40e7847b026e11bc522447b949211be14685f2877b14dc337866d0d6634dc67387a50ea603542e785630abe18dc28582d916390e361d2854d15e10b6614986288347015c1f880a9071e0e943cc821d03461e9469b81bf05b215342a5838d14da2bec5298d41011e1a7454a438d874a02a429b805707e2068c3ce87a51a6e06fc16c854b19ce16e43a983b906da297431b89d085b30db452c41a380ae0fc41d2804f015200e40e7827f0346152c5e58b0e834709fc02b83f1074a14b4338866d05b215340d180070bca30e216cc3a50aae3074587427f8bba300a0d1c3a50f3208742ab80d50b9e19542b140a98072073c0008ac714762ad405482d908de09fc1d2852f0a9a152c5798b0d0ec22a6c1c687030ec6068c538438d80ae0ef213fc46f015200e40e7800114762ad402b8ac70ce20c2c1828ae5005e09fc1208a710b9a0374297887684ff00e40e78001147611bc0548ab500ae2b1c13f81a30e0634dc0df838d14ad068e02b81a3161a14fc2dc82a30edd09fe23780a90072073c0008a3b156a015c5638a9b04fe295c0df86b30b92068c6be8b0c834719c4337854b18aa173415181a284ff00e40e7800104fe28ea0d1c21d034511be16c80a90072073c0008a3b156a015c563830b060a090c58483f10e0634dc0df8a5708de2b940178c0f01ba29c464f827f84fe2a6a237cab500ae2b1c58483f10e060ef669b81bf06da295a16cc039039e2bf2054c039039e000455a8ac706160c141cc80a91bde2bf416382431612089455a830506121a1431d8a9b059a30d458642c78ce20c2c182854d045609042e640a9873200e40e7800114762ad4563830b05fe14b41d2836b043614bc1eb82c715fa111c0608c1314ae189c583821903fe02a43528a7105ca1dba163c039039e2a6c1cc836b039e000451d844702722a12152c36d1796086213fc13904c7053454241a799ce1d4c2278d4c82970db457e408b884e344201cc14b077a11ec28880390ce219bc0bd808b074a2b941ab81a706be141428385270a5606445838b0b04c611bc3214263956a05e4182866d06120b1c586853f055618e432985f710ca264c47c858b09d5069e0a5847b01160e9455a800115e637bc0d381ab8cde190c322844f05461aa2045c3bd08f6052c55a8057007214bc27d84ed034e15442a58af3161211b432382a30b721bfc69581ab14ae) (ReplayFast.packedGroup 6 0x28b43ae8a430c9a0d540d6834f0cea01742f589b280071db40c58a2b1a1202240788a43021e17dc213861906d217d42c480030f2d001629a8063000a022c516404f800200a451c802b8072070417f8309077200aa022c039038a00040148a3b03820bfc1848399073628d451c802b808a0daa014c383007207040e2800105fe0c240158029073237bc1b58afd008b1114223829d022500a601c81c5005601641c18045011a1d6c35d804f0052052c52b408d805600e40e28045074a154c58686710cde0d742968cfb161206d40d8852f17b20edc3ae844f14e204dc54d4045807207140158ac703822b5c02c838315ca00bc02786b30d6e339c38c804516120edc5388afd15ae0e5c17f830502c2137c1aa8174809f00e40e28ac703822b5c06c80df027e098c52b40458ce2153c2e685c3043a08f42e78a7101ba361a015c0390ce219bc29a839f008a0d7429683a519f6154c027802b0f86023432c85c516390236338866d1abe158c2e7808d198e2c0461c8b0e811b19c43368ac918722b12015c04f007201141d28553036e06d40d886710cde14b41ae8cfb073e14d43ce8ce717b2113c0158acf15961d741db8a8f026e299a015c39f0a6a1e746738bd9089e1e9469b8059018200a401580d1022204cc04680f106da2a0a068c0d114ba1d7452440d181a21d741b68b048183020409f813d01be037404680c101a30db454c40c18b1a04cc06880f114bd02365238cad1491013e01c8045009e070455f8ad506da2f2c527826115b101161cf853500b200e40e08045011a2afc5688add0182064c0c68583015300bc3cf87a50eda34dc614808107ae037c06e8a4f1a1a29a2046c045073e14d402c80390cca02a401780ef144e04fc09e8aa101d6196458e846d011903be01c80c1052e00bc1cf853500b2199409f813d143e29e45a48a890cb203ae67e88850f3e1e743b68ce7014230a45ec84ab083210d41e684c90ee50306337866d0c5102a60228aeb027e04f453f8a9308923242044c66f0aa60b0c3264045873e14d402c80390382022456887c30f3a339c5ec8d01089e2b44338813f027a29fc549876500ea03c468a813318ee01140da8a6b0b9a1004574408980720704044839f00b2071401780a11852062c21481630f3a1e9469b8081073e14d402c8ce71a020f345ec84c9089e12ac213850b06b2199404680a90cbe04f4077870518c603ac62585f7018103ae0758ac48183037c06e80c081df03ac51240c1879a1b6c36c875f0f161dac1ed84d70a2e161c2ee85b30aee1a8c42288351052103c2f640a98cca288c56f8c7f0eba1b940a0408d8cde015a044c39f0a6a19bc3a7876d19ce1e7c5ec8c3b0f86113c56f80578aa6190a01cc001007202a402b8aab145e022455783a1011a2ac40d18abb01de1e7c3b680c081df14340a940c180ae02a40008a2f01122abc1d080391556068c55d80a1084e1e9469b80c081d7137c23e408d8742068c55d808d157a30ec3cf87a50eda34dc050842701810236337808c818300bc0c58a7b00960a4408780f1151601540a6808101be292a044c05700722aac05481cf0ce20c2c24f82ff09320c1424a817b06ba14b41d2808915621b2c2a68abd04862ae42eb8ab3183a0eec10c86a505260ba455d85eb0ca20eaa044c00100ae28bc55580a90a5a2acc1dc80c11826292c1308ab680bb19c42e640578152000402b80390a6e28c402e879d0b920e3c5148089054603ac5218d410ede28b2044c1a50c9608741128a37011228fa075c0eb05460afc47a8a2c81d719bc6248c55146e31a451f405d800200e402b80a900ba068c32d8a4080bb015c000805d146a14b405485370ce219b40758d5f0ac628f42e785ab07d228e2075c0570002017451a8039146202a429b839901d6157428581a3148103ae2ee8a39182628f202ec00100ae28c405485370a1a0174520865b19fa15842ae8a370732175c1638a3e811b1544234864280bb068c01c40578072068c054808d0b921e7402e839f007203ac077827f0e0634dc02b81bf0a6e19c43368ded0abe173c0a48c3b14b605dc5884149815202342e4879d00ba0e7c29b855f0b9e015c01c80eb01de115c13f87031a6e06fc3a88753089e05240d386470a960b9429d828d14b1069e338866d000e29740bbc2110b59052633885c303562c6a077c39f034603ba075c0a900ba0e7c04685c90f3a00e40d380eb01df058c56640eb807202a404687031a6e17243ce805d073e069c3a88753089e015c0df827f01d603bc1d28383015200e40e782e5031a11ec32386510aae001c1538b0481df044c27540eb815200e4690850b08f6044c58140a18a1a0e840fa405d811a17243ce80a90a6e00e40e7817b034603bc1ae804f0a5a0e94050814902260ee40758bcb05d201740bb85dd0aba087c163854b15f2194457d421f8bba0c2c18282430bd6087c129c225129505de338830b093e1264182849516222bd416386cb04862c3c2f580070bae08943288946829319c424f8499092a2b145788b030d9615345828b010ca2175c2ae40ef8072068c04685c90f3a02a46f680ef02920e8457141498a6e157c2e78057158a2bc422b827f1602311c57f40ef8072068c04685c90f3a1c0c69b86fd0eda015c05485370ce219b40778399075a2b0c57081bf04fe00bc6148a5315ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5c010812d023205e64048017003a03340bc87e687870f0c1dc884f0c120be433f84b9101e184c41943c390a6213c308880e877305cc1dc83bd877a20fa1dcc3b90cda214a1dec689109d0eee1748db287730c8462943b7801e005c55343b186860c8c62943ad868a24221d5c7e30176201a1d2cb2317220e745c743979a26204a1c6c66d065e314a1bbc4c7099a27aa1b6c36d10421a2440f436d8d221a5c426436984ce370a1afc1ad19690d764948b1f1642037c5a2435986b22c9c5d8813f170d0d661ac8b23027a2e321acc13b02722cca1abc2470502090218dc24713be0a9217bc5a919bd0b6628e87268597131c6a242c78d5e03a2161c33702bb20540ae42ad865219fa107c11b1b29082e105820f06190aa615682a917c10aae5d782ab17410afe2a58c650af607e2147c073191109b6263828f09ad01260248d19070214a42e340938afa024c1b04011802209b215ec0111b010ad60088d3a8243004409042a78022350a152c011188909be008826e85430044552429d8022326a140c01117ad09fe008861484d300446594263802232fa130c011168509760088b12846b00442c9421f802225e2085c011021508660088d048403004467d41ff802218820fcc011199d07d60088504804b004401241bf82c2356a0dbc0110fb635fa0d5c6710cda146c2d541a7810e00fc0aa41a58a9e08f42e6405380020c2c17f8213018a014a0d1c0231269062e0088219042a023c641405d801a349200cc9a10d2e2792008c019108600440c5401980ba00620cbc0a5162905c622487ae8033065c008c0110031054e1a08c5a803300640a9884280230064008884282a72144349884a80b308040fc8bfa80a70c2c0a9401989b6006200fcc2d0baa30c200cc4df00a605c400c801f09b2033c626883100b22c042008a6e80b30d7c578405380a6210c0b980590ce6065a02cc0531086016402ec4d900b9016602c8822832f016441341959a3a3772029c18b00a614020b1c30302c5014e26a80118022014a0c5c8270d2e21420bcc0bb049a2d720bbc4c509ad058e0e7835482a7000410a4005800a37ba0a5c00106160bfc10a4149817a145a09bc39f166d044e39c8b148213046c5dc40ef873a2dda075c571010d036608186c681a31b9c26b40c1867a1b32008c7af05ea168c19784c10022055459d84fb018231bc1aa833f1a8e15c44e240c18f5e0cbc260801102aa13cc2818cea8153168417a40a1865a168c33e408d865a138a045cddd02362052044c11916bd02062d1871280f31b2414040118022007c6f382af0169018e197815480bb19b42608c4c80b32144345885480ab0d04678405390a21a2442a405187423622027c26b064a174a022c57b0afe091a01cc4ed09ee16ba017c50f0abd00ae2598da28053153c2e64023937e16d44e64005857a28dc1cd8a34800705e43cd4001807200141cc8d4b000a000c01c81c5000228dc57983a115e200ac5704005800600e40e081c50046013c0148ad315e601e400285270a56065c0ca8af515f2017403185630f3e1db4050818b084e3444540400580b2013c01c81c5000600a4579850d158607045698023005e011404480550116064c04680a915ee08d43cf87a50eda34dc6148081027a0f5c0288053152a00143da8a6c815319c43378cfb15862b4c17f830506aa0d3c3ef408d95ea19c424f866f092a294c1fc837703fe0f6457b87fb19f5022e04480550052000c57a804f00720714579850d158619c4337817b033635bc023854f14a60ddc57b40558072000c01481c115a6008c18582ff00aa0862044c039038a000c0148af303822b4c011804f005e0004338866d01121e7c3b680a1185204f421383d7027e2a542d88a81197a063c688408980f2000c0148af100722b0c0e28af303822b4c027866d0ac608d402e8af7031a17943184079800600a401c8ac3038a2bcc33885cf0bae042457b405d8cde19b432f862915f101660148003004600e456180df14a607045698055829a16da014c17b007200a429585270aaa013c01181c1038a01545638abf159a2b2456280590c0e018a02cc6710b9e17442e18aca80ab05ec01c8029032e0644295852700f215540278023038219c42ef805d0112016402a4089807207140e080230aaa01e42ef839715ad015603c805501120f0a02aca9100aa02a411a87ab15b50226031813d1541018e32f85630f3e1db40c583f7027a29e40a68a4880bb2b5409e8a9880b3173c2ee85d70b862c3a027c0450046000c01c81c115c22b8c5688555027a181c5494045800600e40bd852d005200ac57840298ce219bc1af8dd88047000c01c8001146e155403c83fd1471001618583051a1a091a001c045007207140008029147614d4518804f146a1434215817b0cde19c40018001007200a40e28a3b008a0014516805900c61414011801f00ea0a840998a29035a0edc02e8a3e80c706c40da854f147e0edc09b8a2880b314d4338866f089e0e2c02f8a2900b214140da876e80b3007c15040058006011401c8001005228c40e08a330ce219bc17f830502f61d7452185530a0a0d541a78826800700e40e28001005228ec0278a350a1a011429a8a31038228cc1ac866f05fe0c1433684ed0a4e14ac0cb8195147a290416585dd0cbe1e7c3b6818b145600141c5844f0006) (q (ReplayFast.packedGroup 6 0xe2600d84210711085e057818f042d13b61958cda897702ac25d44eb8b4e18b2271c4a509c509c6138808889cf079410944e3894e27621fdc6170c1e22d21a9c8eb0d1a23c2149c89f0d122282124c8ef0d1223c205ac8830d222282048c25d0485020620d845709c61ebc260871309ce0c8c1248c6f0526379c0408dd10b2205cc3368da106a6024405a803d08fa12041fc857103620762124c4570836138c6f384c10102139c6e88c5d0e261ebc0b98b29064619b46d0824906a70d4c17485308493164423e84810e9a0fe42b8828d0492077c2a783fb0be113a600a8009021d139e20d845700c605cc66187ae89c7115c44a8173013e282c3498a0889bb09742f744578836138c054841b09ba138c2ad8895135605bc22b44e3941226ac34a8a0a81ef03dc12044dd940e26ac34b8a0a88af241c12b89db08ae239c4f480a51ac1136e13882cc897702bc012449f8c26040c65844998b4e166403044958e7233e223dc4a10c0a0d8a20dc41b141911be3378cb688af0cdc473441b88361a2c505444d85ce368417d8ca488970d240b540e980fe03a220dc41b02e626aa216c02701c5047e2d280b3023d0da619c8368885702cc6b14429813a33fa20dca07141a10163448a0a81a303441654401823226221d5c26107550ffe260808087fb1ba437586c10e5a1c1a101c4cd0b6a030c34f8c7d0a2d04ce1018cdc81ef03dc03a813285ef079417b43f986460a821fbc56d0be50fc62be8c648787027407f8062845b134c116816a809b0cbc02687cd0786018a056c0ad016200921f4c51d0a360c621e8cb3716ea03745fb404d809a0ffc2dd8318879f128404982f4821b107425d84750c4a30bc0868cff018a11321e1cd190631012619784c10092018c02688870702149418c43bd8f5e0bd422484390126018a1ddc74b0d621b0c1a843b9877202fc05d88d4877324f405e88aa875b33341d683b78d221a5c50e43ad999a0eb44dd43b184d205aa1d6c68913710eae0f282fb04e20854628804700490ea616982d712b90e5e25985c683f7375c6c2405983f601621afc84112ce27d430b8a10830309340f18cf90e1a060215fc9c70d1a274a15ec5230afa018215ac50f0ab9003e00782be8317003c0c542a5801e1802150c00f05790a7600782b4850f003c1434121801e048213fc00f054109a600782a484c7003c14e4199801e0662130c00f04fd09760078268846b003c131422d801e098210fc00f04b907fe007823483f3003c10f410b801e042a0fac00f03fd05e600781f880c3003c0fa4025801e0092010c0611af9005e1d4867e801f0d7c0bc822d001e005c0b98020845b05cc116402180421f721afc17906be0ef4429435f801e005c3f0835f0fc908b61168824872b099c36040218fc6003c010438d832232ea1b6c4bd0b8d0d5e2f8857b0be501060ee804103ad0a4e149828c868709c4395432d874a2c8c5c7839507422e4a18cc32f0cf90c2e28e851b08490ae61a2830704e60d5a02cc0591699082e000820a849f0c043114231849e08c2153c31f18dd059e181816681270f9404942a1815e0a9a14ec66d1aad06660cc829c850f19b44b4425585b6112a0c0c319198105fe000828682f70cfc4fb416786160a8208bc1e5091503361268032802f0cb400b40898cda373a010c6950fc9007616882671079005e2d18db0801f19b4007832d18a6003c19682b902f603341a1835306820cfc26e817f003a027c04e814d0302045c00b825500661fda00bc021002e04b44c887f106da0224406411786822022066c00f05720abc08b809e803b005c00e816701990db61d587f086bf1a4c4244117822e209213dc4c704f50ae61af82b906d90a5614a82ea86db05cc412435f8ab6003a155c5e5048905fe0bf817b0646084c15543438cda0ec215cc8490d2a213a019c2cb017600ca0c0c18102f60c9414c41a1868e0682158c2e506bd08b6429868b109d089e2638cdc82fb092c1a84179801e1f9a09ac22d044e2f7a08bc6991091003e158811702fa04d40078295109e05e434587af0ffd05e60bc82cf01fe0ae43be87450dc21fdc08c814085731fbc19b8ca30e8231041cb417982de213c34b8104801f213c0bc817d065204d4007801d0982055405a83290d2a354c424417990a60ac41678117026a0ae43fe88190efa1d046208691106e05bc0bc42b98d1604d2151c3271bd105f608b82b105560baa0bcc7f3087e20b208bc117026b0aac412411785620b941a181170d2e05bc41f4117822e0eb43ec4117859e045c1c6813502f20cdc1a887411882344c345882e82f30e3434587f4822f0b3c00b801d06620adc15c83451002328c06687410e86310408b8b6d0fee02ec4044117868a0cc408b87eb1a26201208bc017003a0d140668331054605f440787f7028e377405d817914ca2d9408b86690a7e16e42fc87010e6e18fa1a1c2b1059e0aac3fe83430fe60cdc65187410fe60cdc6208d1310590d0e1a3816f071a0db441b42b18fb60edc6d940638982018a155c34305d20ee2154c3bb05520aac5d342a985620aa45ee43bb97ea0aa45d743b98fb60d0c1db83ba86870ee41a183cf06821fac3f483c30fda0cfc0108017025a0f4412687d687a30d0c19f87ef05a605f41a98bdd09fa2e9c5f982b11b162fd21e7c3b90682200419f881b0686) (ReplayFast.packedGroup 6 0x4b61ad871480eb01d40964135854e04d45b5822516cd0ac61588360857f159c2f842b18b0a0c32153cbfd17ce088c5bd41638aaa058a143c2190aad09fe2958cd084a70b0447e422b83ca09f20f4c3450561079e108827e83830d2418d41b9865e0a1a0d5c32903f219fa0d1c6970d32251a0c0c1a31259044e29f81810d2e253400c81810d2e154c17a858713e2063c44f81ab014a044c367419789ae1b5c0d54181934626842a98197016a26ec498818111fd06ae052824d1b31065e4d089a3098a129c26b878d0e72154c44182f50b0e065c47f41a38d2624aa0c7c6971221054601e8466808f0a74031403f8336012c0238062807b00f401f4003831e154c0018150831f000c059418783ca06e20b1c86d10b6030c447415187fe0a4a076c0ed10d9052643480c3111903be021838081db223c34f885a8167226c349889e8113086c6578214800b0fa42b94003800a000c08b8553063e000c1538da1068200142fb83ff00a601540a985b3016e092406084c709ae1e2c620876919ba260c2eb897e80a732640f281c1035e139c65d84bb1b720982002c0050aa6000c153834103ca0c7c6d082e902da1d240598cdf09ce00041058c930b89001626a84130aa6000c076800502da0d040f2831f1972014c093830d011200040a581ab0b56139c2928cd280a70a9c174831f1b421712002c553063e000c1a081e5000a36440c78086800b000c2a980ed068208ac18f8da1054e0ba40f285f71972171418680890296014c0d58005057d03b618f82a719b201542a781c103d2170a06ac73113a102e62da8a18815f1a4c3448a1a8007000c2a980b9018e17dc18f8da118f60d4c23a83ab094a02bc06881190b8e248a063c5a51b5102e62a980030172169406385eb063e122c0b1842a818f000c05c85f701a6154c2d2814b18f60c7c245874908560c1c18181e701fe0d5416781cd0382140c2a682490bda131c2aa810b00f6044440a815a817317dc2a9831f1b42000c06a84d5082a034c63d80b306ba0d4c2aa8b6916f62dac5b085d902322642055c08506ea0f22001c553063e36842fb800307fe1742001c5f701a6000c2a9831f1b4213542fb80b9069a104c0f8855516f62dac2ec899101560bd42d380ef16ee031c5b380ed1a16071c5bf8b6f0cae2862076cb7b16ee14e41cc81f1089e0d742b6814d041a08445ec8b5b01da00c43ab81c91942061c2a440ef8bb20e441298b6681570d4c060806d823200de19d826c800717dc06985f70aa602e426a80ef07fe0924060831f1b4202ac5b4841100fa131c2e7831f069a07c42f8855903a607440e5835500620c0c0c78213010e02740a6806d006e000c49a825f0e2e135c650878f03121cec1d140ab89aa03bc20880aa815f03446f2826c8157154c05c85f707fe030412485cf069a07c42f885ef015e0d742b4859504c21e0c0558151042219bc1e8803103121bdc38c836107d6034449a825f1bc103be2fb814901a6135420b8553017217dc1a681f101de13ec043806d00d615545bd8b6b16ee2d9c2ec80c682930d4c06080d10be903be26a8417017217dc057835d013a05440a482f50f0619b41e880930aaa15b45bd8b6b03460fac077414986a6052401b8b3d165a171c2ec89468bef05b42a945f58b8e25322f6c4d50905177e3468a1c8aa3154449f80bd11591776475869311dd175e26285168ba715bc030414982921a4c344807f1395052603f89c90d1a273a05cc553063e368405c40a18e42028205cc5b30aa605b406a83ff0492030426384d701a21e2c620876919ba02e40a4891c8ba3092406084c701a2135c3c58c41085b337449240ef81ba03ba0f4c1e91a6503b61e48475198902e626380b8818312a425389e681730b2c66e891a806f0b2c05d842c80072dac5ef8ba9171603045fc80b9006e03b400145c78d121a4c4a443ab87561a2434989fc8757280434689fa837306e41d5830c8b8b0d040f2831f04ee31640a989dd1b6d16e60f281af071a12ec6dc82008b6f01bc63943ab84e606ec1d545ad8c26237a2c9cb6f01b62d3a2c6c0dd16f9162e20f83ee8b13025c3d8454996de2fbc06e8b32831f063c6ba451982da034a1a1cd4b0a31049609283428a3315240ee851903a9160e0ec871b18e915562c180bb0aa9160e46d80bf11610afe26a82bf139915e6038806703b915de2f883570b99034626380d08adb2cb4590856d16790d660a683588adb17641dc4441931a11040874561893a36fc1864557804a12ec04d4555817a250a057c0af08820d722a9c521055e14fa2a8c0bf0176235a29fc4d5075914ee4978689125914c637a815e8a5714ac34c869114351486290852d8d2e1a6450c452b936a1a344dd4521936a1a4c4dc43f187e2148446343f1817a02fc453426387e2098a290c0bb124d1466290857289fb21cc27e889085870464161450f8b02371a284c50f075214244ba43fb87f62372287c3a90a1d144e0c68c3e8a23250405e88ae8a1f0b8416e89548a130b7c4a845058a0a25744db8617134914164d3895f0c1e2562281c32b061a1c3c0f285cc8a03131444744fd913a185c43a43a985b60ea221ac4a9094a224a09bc60f086901463e08051026e30421d8c349076113b60f284ec8457352c1158c5a89f702bc01fc03f00c513de08780250156018a279c41f07a9))) (q (ReplayFast.packedGroup 6 0x16741fb427f8a42348a110c337044103ee07d84e2847708ec2dc40538656014a131c49304c5005e337801684f30b541338dd3087d016602c803084db36ac0ef4221867a24c2104c4c105ea16440d541a388aa30320ccc3df07ca17a2066c0cd0049064e0f285130b2a066207bc1931ae5008e00c8279004603dc26a8d67031e0eb20c0c40b057e07fc1fb84dc8023082400840f784f2008c0c784d5044209fa03dc1af010601ea068c30701ed03360f587a68047068c18e8da1004606041db81a3019a0cf464786ed0e22113c09880d10c8e0a9c19e829301760ba46278c8103c60934117819d05510346011844f09aa09b2066c0190492379c2ee40238102008c29640458b3a17ca019ca050d12280a011c1a30302008c0c083b7008a379c0198293008a379c0018c8108520332019c0451bce00cc21a84c706b500ce0228de701a212a42528a04804702bc02284bf098602cc38987af0b2e07e40f180bb049a0cf42638d450dda1c44117819d1a3e0c740198c95013a01f403f82e902aa008c14b856b03b514b60d183b70bba0edc0228de7049106060c0891482ef05dc698449f988234c20d1c3b718f106060c0852d063505de37381768303127c0d18180893f00646b3849f0a7514b600c8de7032d138e3028276876f138c16084e3076e08944b0852b9bce0062020c1d7008235621fbc40b07ed13ee31b887a89c705b429f82218652088400c44c58c6e265a261c32918f6354c13d44a793e61a244f8449f8d22253a242c9db0c6e25fa05cc0b913e10ff634b896e876f0edc1a68521044702a400c42219aa614820acc14702320ff40ac822304421be20cac337032901e6133833900f10bee17d87b888cf01dc097442d8a960182212c5810401105e3778d1e801f003c122408b85c2022a1e8c34507a100fe19784c10de600fa202c4050d3d04de20c8136882b0314222842485370b9414d40a39aca028a1edc54300090e562cf85f286eb103c69643259a520baa0e0cdb9038109c60f2834504e1044e18b839480db0c941ed40379ba23174097401980da0dd403680370952279c4f2832f008a276c24288d10236044c4bf8da10031044e19d8637192d00de036837500da0064036804513b60c84468811b006e044a1bac16d0031044e6d0897e80db044c036852c85870b5c161424385ba0c3c1a8406d84860bd42c384c1011a044c34b834d008a1354505806d082a130c1a684a709ae1e3439c8b1506e910560528bea880b310c0bec311066a05f2121c3b70227090c290816d048614840228de3094e135c3c58c41008a378c2ee8cdd02260c0a14ec29d02a90da608e811b1175090e20b8045080a090c0b687cf00da0bd42c384a709aa2fac05284d70f1a1ce458a89a2808f0d8c00d80151ba2011a121c41709aa05d4022840509aa090c136c74d08f9090e02284d508fa01142028081094e378c26b878b0e52310417a859b007e0cbc1368da10486105445c88b106d22312121c2f50b22090c3d7426d894e23bc44f811b01a209b44a6833b18de0b9c4ca440589aa0eb40b68404882f105c15784d502da0eb220bc2af008a101220accdd17b6323a202cde304921014506841513e510161248de3080a1a244f88415894e135c3c58c411a620a4a1fcc2e51b090da608e863706d10a8608e811b10ad09f643782df110107b6197827d024e07b415043db831a139a0cfc63303d10436167819e8183047408d88c4808b030402280188183030402289e50d26278a060c16d018201144f2868913ce000c46887af05ea131c2c8859b07b6043426b43db8f16310466e817b12fd0436271810d007e090a022c04507f210545e480a5094e0bd42c38375162a1ce41ed4415808a000c03643f98a7e01160b6804487b71e340bb41f58a1e10541b0404b80960762022c4d502ea01142ee80c1008a000c2538249064631bc17a87af059e161c2cd85910c12229442d80a51b420ba446288b9007e099c18a824311c2040c14287230e4a1cf43aa8d96831f0c741748c6e808b13540228174824f170443c406d831e23fa022c06d01820d0400180af064631bc17482f50f5e00e41d781f50c3a049c0228cb91ae1044e6d680ae80db105c06084c70006129c036832318de0bd43d785870b36164421680a502f60ba401f824309ae1e2c3c68c410e72192466e83db132a2614089895684870d040fa83f90b8215a40ec82450486019c69a81eb0216018a216c4c70006129c26b878b188233740bd88fa80db129c0bd806d054d105e26a81750182129c2638293064631bc26b878b18823374173887a87f306c41fc42bf8b820afa20ac1ed04850f460d683ab8f4209f20c3c001030d0e8e35281d886eb27c434b89a28227123424f40d9898e0362060c0c11272129c0608113032e0c8c0b688b1098e135c3c58c411b4210b218dc94d0d26252a0cbc94d0d12253a060c197094e000c4818113063605b40608323094619fc27188d1019a027422480628637129c44540c18182065e0cb888b0226034418d435382da177213dc90f0d2624420cbc11306a60dd413d816d11b613140cb4375822605b46ef835b89ae1e2c62080ec86a7000c43080d102da229218dc16d11a1057608c82db02b90c0e4c8869313290b064b6869312dd02be05785df14310a9e4cb8689132908964b7868912e1) (q (ReplayFast.packedGroup 6 0x67400b80eb06a6048c199849304861d1c36987430e3e1ebc304801d01fe205c0314123820a0812075c2c5033a095402fc35304ae0a9a00bc2c5084a0abc162819d002d00be04c830c802f05d400b84570cda1304082802f01ba036c0f181770c8e0bac5a88c0d166a00f4665805f023a2ed40b28dcd1aed017e24b8257085100be082817703c6191c1758bf4802f109405b801709a6041401f805f005e00240b3402f820a00fc10c8425005e016e00984c10cda0bd4054859118ba0d8403184b9094100be227842503c60bac0758bc702462e9c1c88c75010e072c02d8bed0a5e0e640178bf080bf00fc10c844f084a04a40ea81e305d603ac5e38123072231d404381cb17da14bc1cc8bf100be00ba0eac03f02cf00f4175812384da03aa00bc4d30cda0d240938da502460414260832f007e0bac00b822d007a077c1f4816709fe107c2508d5306c1005e19784c10cda07ac186801704ed03ae0ea81d7007a03aa296c10504fd14ae0b683fc89e302940b68480833b06740b682c0833b0b14249827f020a06741024431817602f41dd42b38dd21bac39682b308621b02272c33b028e13940f08964884b03a444d409b83d62c5c04d824118ae3164212440d89e21032294c6110c2627f2279c4f31b7604ba1d5c345075507061a4832b09da07041304521864231ba28fc57b17861732289c4fb113d144618d899c8a071a2c4e8450184b609444a544fb91361a5444144eb8ad2174a271cc05180e0e7459944dd8cfe319400b84ea809f0b940274397876a1ea2181c11b1355086e181821a86f714a41cb436d86d633242dd837b0f2a0db226bc2df1af112e620e8421021d0ab625982ac876f0edc4d544178d2a274219ec7331aa104de07f813685270cf405d841719c509a61498268886b046c08e88be85330c240008298885f03a413f419d86ee0b4c08c833b04ce09fc66e86eb0dc21cb4159819d1b06050c03e824b098203a404f8571007e07621fbc3fb05a60d520f1c3f705c20b7c0f143f7886a0b74217810507ee0b8425c44d58a3e14942f9402f97a200ba1afc1731369000e001835e837b000c0de44c7800619aa199c0030665130e00188f2897b000c45444b9800621fa256c00313a912a60018920894f000c4a944a5800625f224bc00312e5124e001898e890f000c4fc44818006233a221c003117910d600189ac885f000c4b34429800623da1fec00311450fee001898087ef000c44b43ed800624da1ddc00312750dce00188d286ab000c4b14353800626ba19fc00313c10cd60018a128493000c4a2407780ee01a41e4424786060f22059c0b3049236f4195824684e7136425041258a96110c0928642849302cc6de83451932092412e82d104e6140a181c47908b909262cf8dca816708ac047832b04920c0c1c680b2849305ec113c2490447089c111431b93a21a2c4e943038b3e02ca123c1e51b9231420b3c25d02ce091a16ac51b085d0b46337867100c10b2e0018a13131e0b544b542c580062852160c00311d10a9e001890a85270a4c459860f116d0a4e30885ac8433086400186fa82fb1c2c0be424b8006271a10cc00310fe2174125886684270cac10c84bb042509fe001889884f717346cd426987f623b212ac4c1013f000c04f4249943a26e43478a18844f1a2c34389b4844b264434a8976844726ec34a8a1a842b12bc37486ed0f921ab40af8d690a2d061e26087af05ea1e4c0498186813f023404f4205800625aa082c0030209078e001887f020a256a0cbc68b1405061e670821e82ef000c102415b84a20cd468e8ce281d3000c04f40e5800627aa06cc2690481035604181d8816707941a2846f04ba07941a2846f18b606ec0c38261042902be24c8cba804703d408740198a2202fc05d88d88007008c001801907fa258200cc0230032000c16040198a56008c11280038006135400c827e80670b741dd401980060d4c0018033015e0c8c00c84bd0cfe182463d827b062a1a0c0ab8c6f1b420b3c1818267044e036408c833b0dd21bb4375871f0da61b84396828501fe018c04e83ed00060c0c13380af003231ec13d80b301aa1a4c12c80e914062ea44e884750261035650c89ff04aa360c0408475139900ce001831b06a6000c05783230166006463d827b049a078c18a86830b0e0b2c05d833d01ca1ba437686eb0e121c7c38886e1040e08bc04e819d00c603fc0198003017100ce2638003015e0c8c00c84bd0cfe182463d827b062a0b7c14286c7028209941818111067e0b9c1624003844614fc001803302da05ec12480d9054d000e26a83ad0006056c20d829302da0c841a08355059e09240bd82a7044e046437586e108ea360c06a415b85260c84001834106aa0b3c0b68249094e046c00c81771a6202f424386eb18d61b841c183850286035403e840b06e62e2205ac2d107ed000e00184d504460eb2001c0191bce000c0cb8321016a379c6d0816d19020924153824d028e0cf416580bb04ce1ba43348a6519da046454640b5816a0062076c4fb113d02d605480b502da03b4620878b0a02135c25488a081cb0b2c05d833d082d009e072802702b5000e00184d50032031c240441588de087a1fbc30f130d0f7e3338a1c808b15bc02243b7937218dc4bb435b9262030c4d14137895a04da18ec4b90829098e24b8262852f) (ReplayFast.packedGroup 6 0x14c0b685e50b7e31840a5838d197608d4637823b029a029c0e6833500aa16dc6e08603165e2cc409c8242812302340b6808d02f60234207840b04fe0d7c1ff85710b9e005c05f82c104920ddc6a2820501ca0cfc1628214811b103c2e780eb0656102c20780910196054c33c80f302be14b4050808c82bf103c1d641538ae2103c2f585a30759032e6de81e5016608ac2f282710196062a048c40f02e900762078091003a15c42f581530b4636bc1d641538ae20074048840b081e054c0bd817482a717ac0b68219035a1efc1d6852d001e34d419e40d98366035200ec40f04fe00741b3840f003a09fc2b88257012217ac15381e506fe0b041a48c990381007620785cf002e024413f840b01b20d5400e83fb094a0f340a984a900a637542144153881e00741fd80d902da110c266827f017a14b4253840b094a0d542e780171a8a15c410a401d881e14b4102835501b205b420785cf002e199c048840b04fe0c5c13382d302be054c00e8341042e120429583cd09e20b8a10bc147023210fc19d82b2803b199c00e843f02b21ba41f684950985054e06c840f05a6099c2e78017062e103c0b6809100a6173c00b866704920564160405386420d040a9805318dd057e205840f05a6099c2e78017062e0d5406c816d0a5a199c04884ad06e6085c1dd84af068213943e3815f0b0e34ba1aac40f0a5a173c00b86730589085e33383fb06aa0fdc133831702b1024604885e70816103c10b82c102f60db619a852d04fe081419f85cf002e18441bb84c701ca02f410a8d12842f05b404840d9881e0d4a048c40f012209fc1b383528123103c0ba840f04fe1794048821700bd024613f83490b7e017c0a581e506560c34628838d0476024406c436784a209221afc40f0a59087611f821c858b0cd4102861105890cf614681d88673306461382a516810cce30186428247048c12d850486530ca44c842b78f120ada196c69513410ca631b8a18843b16fc10e431b888a0142185c31103290ac63c482b0860f17ec21642ff8532305a16ac3990abd0aee1cc8ce8856f0e641c542b187323402156c3990ac506761d0819c85530e7c0ce42a5873a067214cc39b033900ce187803284ab321412a41678a6e059a149c32906d90936126829281a30c04068426d8bc60b520d5c26d035509f617f8298849f0ab429641598672056211dc32b0475034612780d084df0c5c29841f5812e07d2112c2d105490876168826e83f3279434589e6830f06dc0c381d3929a1a2c4a741b793e21a2c4f941878242101409ac8ef0d1623c2090c9110d16244a08ac05108ee11cc1bc40a783ca0c7c1a0830c81330ac4250407f80fe0672023cbef02422cca002c4b306161364197832d000a0ecc2a385730412061c1d985471bd213a4643403984fa0b741708874800b0cb43d782f509660c2c26c866d000a11dc2b8856b007216bc1d784ff0afa011c250403989661ebc17a849919c20cbc18d84b305ea16640d5803880b711041ae400585ea029c196847f02de05cc259830b09b2137c0028099007a072c39a8ce5010e016c2a28569059209142898135022a0aa46aa83f104b60ee208ac2251245016e17a85730b46082402d40a78bc60f6a04cc4df09b205cc17a87af065a01240ce80050132138c596834f060e0cb43d782f5065e05cc259830b09b2029c3168115057633840c38361178a37a2053c61f06be16440db409989c612cc09f807f074a144c2c881b70ad207e46708039978a0d82002c32d0f5e11fc17a816f065e05cc26c84df096619b40e980a7000a16442b481f909d606e4175841f0bfe338423882b701320c32002c0390009029e0e481cf033a01243d781f10ab600143c982e507260d2c289821d00fe2cdc5958b390062172c053432d8f5e0bd419784d90cda112421c831b812637a20a4c5510292216205cc0b912990c66271819c86071a5418188ca860f176459e8c15073a308a15dc96d05be0b744d842b9844235e214ec32d033909de3c1837b06f909b6259852c84ab035c15d824084670e140ce41658b9e05920ffc4d5070107ae15f8c6c8377162c0ff4091860e09d404841619222095c4dc412b9142227c34588828243037c5a7410b8b9e03aa07ac59317dd032626a8cf4801f03d42cd832f0ce6173c00b83470cda09fc064800f057206b418682ab03d60d7401e812081930cbc33985cf002e0d1c0b080c9046606ec20a40f58ce6173c00b80f5025606b406440f58632330c03140c9801e032406586730b9e005c1a3852d0cda1304054803f00c607d40b4810b094203d4012803d0f5e338431683e903b1003e33985cf002e0d1c0b58491065e06b400783aa80a30f24028819c84970d9c0ce422d88b6122422c41d5864e0a7204cc09906c10676116899d0a06274c0ea824b04da26f423989c1095609540ce8889014a0bd42c3833d137d09b628189d3082e02a44e64255849605bc466419d92020d34288819d0495090e121864f0cb62e62121cb970caa2e72116c1730495075612581d502e626720eac31b13a2270c125816f119a0cdc1708ddd18821d044448ca3120206762ad84171399059e69f87c482cb368400b407380e61f2a094c96f1406185c50e412392da14a450b861713f503ae00b8673075902fe21884bd017e0dca00ec3fd049a12f200bc27f058a)))) (q (q (ReplayFast.packedGroup 6 0xcac25d80030ab60284057c1b104c232ec0e2838d04690286211827507aa03f4224862a813706b432340978006019c0d881af035a13b4023832b03ca05bc28482eb012e026c24d849d061a08e4143842101f2108c32680a08137000c0b7804700ce06b40d881af09da0cac25a809b1b1619fc113409b80060bac284832b096a026c0988c71099e37a4113866d079d026e00180a1099e11c423b80870685025e0018067035a011c1758509036206bc19581e502de12d4180830901f6094c0578c9303da12ec04d809704e502be00184ed065605bc6f48749097609d432280a108e6137c23b80df010e00740a940a181ba115a033c00309be000c05080bb00ce011c0b7850905d602bc095807f166502be00182eb0a1211dc23c8457026202bc058811d02360da446080e18d16230a058cb2501622e9a057c62b026213f41508bb28143000c05d8067008e05bc27680e108ee020c1e28479078e0bac0eb819101ca02845e280cf0489028600180bb0c5605bc0338131008e115c175850901ca043c32380af1b76097405040e580060bac284832b1bd208442f98bef0c56048c60540e189da02ec03380470656079439a8087048a090400a80e50e92038417580030656137c6f481e70be6089a072c0030602005427680bb00ce011c087847308761124175864707aa03940c9825d0efd03960eb819104ba089a070c1d104da32ea06fcd1908ba32ea05dc067008e0bdc17580bb01be000c01e832b08e611dc043801509d237a400281e705e9037e001804705d614242ad816f08ae04c432380dd815e0286323813101422ed45fa836904b610d2050c131076e0284060825b174d02ee0018067008e0bac17b800503b902be07682a1176901be26f800280cf000c05d8271068a079419584b509da08ac03784dd000609c4276822b1b7a0bdc195855b03ca0d14237807104aa1e0416480af01be0cac03340af839e150c05740678006019c06e8ca681bf000c1958213039e073406ec4df00060144123827680df000c0378c7708e613da05dc0470166045c113407988f2000a038c4730005011e0b980028067035c028401d832615ca00bc56f0729000e13f8071008e0b0426380e5017a051c21785cf002e19cc333801d020a00cc1658493058a0a9c102843f062a1ba437680030e3e044c369828303e607dc070401d803a01c60bd8032803b011c03c801d00e2113c0de813102ee191c5de4079885e173c00b8105008e081418b82cb0cce1d242158117091603fc0c1824903c2124c03c8147058101c6249842f0b9e005c0198105008e081418b80030596199c0f8834d066a184416080e5067e051c1bb80bd087e09e405d8d93095e0f3409986f10206040412f848f0c6a04b2023c16d006705d421780330215000e0bd817302da000c02381bd026201fc03e80e901ba037c217800f0ae22d845a380710be503a60b68173000604c40de807f085e003c5d4407182be0fcc41d404782e6000c03f816d008e0b9c0de813100e20854217807d0ae207645d480df168e08442f94071800605b4173813102e606f403f81c901d2003c5d480dd16c20f9c2f8404782e6000c23e807f042a05cc296800300fe01f40b2816d00e2047c2b881dd027a011c09f82cb01660554083877103f1011e2a480470af2341a09ec07d027a06f42a48047016606cc6874107820e053463b835c82ab2ea4058c07d01be0d645a3407182e610ba001c07102e6059429680b102aa000c315858d17fd05560b9821500fd01c603880b188ea01fa038c173020a01f40b68483042e086425f832102da1d240aa80b11a0e01c421782970ae2066c0ec42178a320d040b9810502ca000c241807d064205b407485cf001e15c410c8da10a4217cc2f88017141e0b3c2c3850f046e08f410282170ac20764231818300020a34645830d094609941374219978a13a40674217801e15c40ff8050842b003c21741f996b603745c540e982e603a200ec01d08250596190867302e6059421741ed89da06bc012408f812e023c1fa41e38c9e19545df41c180fe32520d3c1f91341056632e812881cf132c62540bb8176046413381590452039a0acc26705a6056200cc0190aa105f6345886a82d30194158403382da09fc019834701d2078c1a981a7054e0eb433681c10b0e168419f80a502fa09240d681ed03ea05a421c87ae83830bd41d641a784fe03a415783ac813f19b43d782f50c3a0af421c405f877e069a019c42f02da14b41028353090e040c13f83ad01521304197809f0cfe0bd4304858700be00cc3b3827f054e0cfc25580a50d36039202fc05f04fd06a621e81a8813300bc04c417f85fa0be40ec817f03b906562b2838e832715bc217851b0a3a15bc3e98173044d062e02e8ce48033006434583f08247048c27e415f8be201cc0284153980a2ccc0ce8c0882970b841854143861e0652075c8ef01971a5446540bf984a2cfc1528c16805f00bc25040a186522822048caa905f2072c65a408d80fe050a029cc09180a0a64603403f85f214f200ec411001f103c205801d00a615c41d6827f0a5a0d4c0f182f50b0e003c12482a702fa029419f400f8b9e19cc00b81ad05ea0aac01f817503b234d4007405382f6103c205857102da0db4160401d8ae20074207840b0b9e023418f809106820ffc0c980b3002e) (q (ReplayFast.packedGroup 6 0x6b403889a905e20bb403f847f012e044423681e912c20b7c08182851756023204bc2f105da0cc41fc801d12c2040c66a40718136025c038809f0cda0ef204fc17b0102011c06e806f013e2ce40c58109024f04d4465409f808e0374037828f0f6e0e5c093812b00322c8204bc07100fe011c04f812b00fa037403780a90f5e0abc0b88005063a11246e88c5d053a119c09c8096813f026c03e806f02d2027c05487af000a1d340b7416980fe01aa0aac9950d16265a0a0c2df09ae046c1768140828f01dc68a40ef81de045c22e80090b0504de2d0810b03ea338208fc06f01ca07aa08bc06f03fd044e058840d044903de03785e881d302c40ea40c38292030c05e811e809f013c44d40e7810a020c01240cb883210ca064c34509b502fe18083451b4d02be2a082b6804306545ba8b6100422dfa048c46519520ad202ccbad1705015e4f686951345013e48782571369007e00e82d713290076023800785be0b6c170865d0cae1984167897712c2015c00e801f000e013c072864100de01c4135846908da3294048805902a90246037872709de09ea02cc06f022e03dc064404f80de01c42b882d908d211b402781d1039607ea027c147053e02fa003c2cf0cc2195c17082db12ee0b7c4b08057003a007c037807101d2197405780070ae2064c16880cb01220ce427a868106d636d402788ff03760162048c1cb03a202443de82c881970b3c25b83e2800f0b3c072800708d60f8a057c5691a2e30da00fc071135209ac0728d6704120a4c4d085690c82092c60d401d844601bc127861f0226148c3a6867b015e19b4074826b01ca0a4c00e845f0c82098c250401d936a07a406581b50502007400f40cb83420b24465846b067206fc1ad8b7e80af0b8416d897705be258413582cf1356015c0658ca512621dec37880dd1b3a232a065c0570ef61bc43bb864905c20b6c4bb82df12c2195c16780cb09f213fc0d580e68197037446589ab019613ec69889a28197037446589ab04d6032c4d48419064e04dc1048cd71b3a02dc0938930826f26a44dd81370f09032e3a680ca81cf088c065c1850255015e17089ab05b60b7c4b0865d0cae198402b8223136a1d344d480dd01960c0c07340579356064402b811b0311015e4d5822d02f615c45e08bbf00f217ec43889a900ae14bc6258ba5099205a20c8c9ab022206420c2c9ab022206140c8c22d02f601e44d48c4b0996062606e88ca830b1dec37880dd119634c4097418383a624b2010c50d004103ae07588ea82e305c4031417b82f602020bec4570056106a0bdc233025d05e622b8de7083505de03785f082eb132c05e8d3119ae1bb424685bc82df0c6c3c9416b808e069a0accb7916ea0a645bb414385ba050a0a5c48513c905060a082f1030904be023812f111e010c06e89f1055e056407289a3120a236c04082570295056615780dd00fe27c44d189d7120a236c17080a50622095c1638838825f02a4021412d88c204ba062c06f177900ee68c8079018900d644580a90255003e072845700720ea42848c8d076a0f041e38079001e173c096803516a62d5428686610a6a0b543cf879d194217243258b4b035a070c5a685f100620d3c2d9803b02d61d62096c00f183e04b43158159185504b600782f50f5e0cbc2c880630f261f440bc8bbb08aa30b201ac085001e173c0968c110cc2143401a82ad0f3e1db465082bb014a0f640c48c2100623564157862b02b23092096c00f0b9e05bc33082ad0f3e1e7465085c90c962f8c0e1812d17ed05be29a800f0b9e143401a82d50f3e1e743b68ca10b920aec32580a5031200c40e1810517be010406d8033065605bc5b3404b810a012a0b9cbc30ff2190a0b7c44101f905b6460840111c905ae464824d1259059e5b88b730cb604a205fc0bf1a7a05566158c2505522cfa0a9c01916f9051e02883190cba195c0c980bf0e4e0ce2010c5330aba33dc01040df81be05aa09fc09b094104ee06e8130822b17cc2f8835709aa153c16883ef0b61025e5938bbb033a2eda043c4c5143901ae023812a808706dc4d14007822a01bc6138097008604ec2dd8cef00de04fc6a48c330a6a001c28380430e6a2dfc67280870cb6176c0a98bbd00d630340b38be8827701bc04b8043027e111c5ca8735028e14d45bf8153181a04ec6728bbc82a73524619865b0a16071c6008be90bc237aa0a3c06f184d025e09f806f012e309a08ac06f022904fe0378c2c827b0bec17541339a4e15d46938029059104b623280308247065c502411f82fa218a08bcc2b05fe309208acc27185a0a6460c40a181421b52047c35d0255000e04780028227319c0014005800a000a085c58f0005041e08a8002820b0dd400141018546000a015c02b000503f66f4800281f70fd400140e9899e000a072c4770005037e268800281bb05bc00140bb8812000a058c4b5000502be2598002814312c4001409b89b2000a04bc2a91681019e338866d11c5008e2508437004500ce0018067096a13b40d681af012e045c01984cf0136367c27f866f014211cc1c4810e8143000c33784ff099e045c19584b51bd20e2425d409b800600cc04b855b00ce06bc276832b08e602bc3158dbb0976043c6f440338006025c08b80670656026c27381c50386137c10d80328137000c0338097013605bc0d68131035e) (ReplayFast.packedGroup 6 0x12c087400980020024157804701ba0046003841b0c8e0044062811d023605b407083688023001c20d80ed010e0edc189868b0306049c00f815a801300040018005020a15c40bb851f0002000c002857102ee041403c806f0b3603bc004839116c60142004c0010012011c06e834a8013001408280010ae205dc058800700f2011c04d866d000a15c43d7832f001201040eb81dd0c3e0a2c0738363005d002619787af0cda0bac1448295061a21f403140018136000c00281050ae205740bb80b102d2000411f8589034a002415782090b36087c09b8041044a0c8c09e4009800a01e400380b1020a000c0008589009a15c40bb815d034a08fc00482cd016605ca004c09b000e106c00280790162041400180010b1201342b8817702ba069405b800916ae07640eb807d010a0b3c1d88059008e049a004c0050ae205dc0ae81a5047e05a408280170416087416881d7014e0baa000c09b000a05a400181050ae205740bb80b1000e00241da811f01ae004c01f81dd03b20d840008527044a128412e83d10bfa042c3fc8055064900260108005025e000c0828587000e01bc00482af0166106c32384c9002205ac1e680c1018a114407680870cce12bc54b8ba916c2036c28a40218136112a008c005000e191c00181050b0e01bc613841b099201bc0a580ed010e0f3433384af16ee2bbc5fc8bb901b6114c28a4009800a05a40018105016201bc00483d1004a0084104821f002214241758c068043026c0108003000a15c40ae810500de16c42928051010a0ec4060806f1771009604d8005025e00241e88021099205a400181050b0e15c40ae80b100f201bc2e78387004a05ac6a785b116ae0f342928051010a00c41d880c1018a018422881e3010e0f7c2578a971752024428a402587a201bc104821f0022142417581a31761004604d866d068200ac19180108043026c0028003020a02c4003807908ae05f420d8341031e019c33d85230c5a00462fe83dd0131002604d800502d2000c2b8815d020a001c0dc817280070114002802102d20b4400880090706031c2b8815d02ee02c4003807900d601c40268025047e02540d28003061a0f040bf83a2804b00140108009070615c4055801100f62d640124021813600440048383000a001c0bc857102ba05dc058807900de014c2e680f30a9e0d8c04f80510006039c1e980a1009a0c1416680df0182058c5304003800a15c403780510006039a008c009000a04142d0800702f215c40bb807900de173c008854b0a9e170468b8dc5013e00a406281e300c22ea40108ba280c300142b8806f177500a6002857100de173c22a8c0117d230b4619865b0041004604d800907060014022857102ba02c41688061015e108c250806b00e10026002857102ee001c008854d001200546364009813600142b881770022001c03983b5020a16840bc80c700de00a408f812f01ae00240ec81dd076235640c782e5006b04ac09380c1017a2d82014c0050ae205dc2a6815d0b99004604d8005018e04142b8815d02ee02c4003807900de01ac044809f00a2004407383d301e60d8c57884a0802316840028571003607bc00880350052075a01ac0050ae201bc028807d02f20b3c1eb804701ba00d4093855500b1004600d80050ae201bc0288083015600040e681c31ab20b2402380dd0696004204fc005020a031c2b880790782346404f801b002a028c0ec80e90d49028e04d8005020a168402280c70ae205740bb806f022a108c100409f800a01e408283c10ae2001c0bb815d013e1c6c2e6409f813600041f780f306c5025e002857103ba05fc14882e90fa9022604d806b000a15c40558045018e04140bb80b100f205a40c082d100e2128421180890782346404b81d903ba1a941488100812f08f40d780cc8113026c0028571030201140b482d1016201ac03884a1084601bc07d8051010602b2038c005030204142d0857100f201bc1f283d307c2014404180e71b7603a4315406b8136001408285a1000e05e4022857102ba05dc058806f0c8e152c02982250666113465283d307c204ac167812f00a201f4073812501fe051406e86dd093e049a02fc5b3025e030c28b405381e61382026c09b061211ea021c0ff007b0ae4093400b8256060c093824d1221001e0728005808e002c05482f5000a16440038176801701c401e8042800f01c423f82af01521ebc00383710015010e09189a8807b109c02182af01521ebc17a847f000a164400381510017026c33680b107d61ec41c480931a96002c0518062800f01bc05480050f5e0bd4291847f009a0abc19780dd008e02c4083803d00be1cd438e801500c6359459d8053193a001c0a481588087042400e8089013e025c035807f008e010c68980bd0dda1bac36986e101c6051404e80ff020604044b04109808e26e4044c06b0212095c090806b021209440e9809f00fe01bc0f2832b091600cc044816b016601b41258155166e04641df8069176d030e0ab80c281f301bc0af40af80de15da032c065015d015e0978056817703e4096401780de005a022c06f008902ae05d80aa82d301bc15f415d80de0d5a09cc5fd035104d619d815c8213027c04b806b00fe35ac097409f808e03740934097808e03740938047066e01c44d489bb00d626e43078337008e26e419d89770442))) (q (q (ReplayFast.packedGroup 5 0x4040988093022607a2003c00900060014082800100f215c406e800700660394315813100ba07f40d68d59007e03440ec8d1b01fa01a42798181006d00260018001000a01e40788009002603740d6807480130004002800905ca039409d4009800a00040a6857101ba03943e88ddb012e077a001c001000a01e42b8806f008e037407287710262017422b8007024e04ac1108c8f0dd2192400180ff0fa203c46ed8d15021e0ae403b82e5003a0d940ed83a7143a280c0a986770195000e000800501ca003400380dd026201e4004814f001609ac172827d0f0a03cc001400b808e001400380dd024e01e400080e50ee2003409780c3018e15c4315800b003a061c0b385051a062e0432a8b848017001403c80070c56011c06e8127000203943b8800d025e030c0638457001604a42d98a7500050026000800501ca1dc4023800701ba049c1108457191e1bac370812b022204040378009021a0d72006c00702d6011c00280dd024e08840728457191e1bb435684cb0ae2017c0bb400780de001407280dd000201e42b882af015201241978037028e03f2001c09b00de02c406e8001000a15c407b81990076128403b80ba8003026c00180050002003400a801b0ae2057405880070cda0abc1978dd101fa03a41b0802280130374023800500de0d7400780f4800f0024003808101ba011c0008015003600142b8815d02ee01bc09780cf026600d2004c0dd008e000c00280790002003408b857102ee0414003806f00123744106814d0422005c00f81c719a60064008824104ba108c05f4019800e00140828003000200246e882110ae205dc03c800d022e007c06e807d008e0b3c04080b3024e04ac00c8058803f0054002857100de014438d8c6c8013011c001800500f200040068117000e15c4037800901f2023a004c0470002005400d80e905d60b3c003808101ba000c002810500f201f40e3801f02e60024064898c803f037402380b3065603f407f82b9028a2384134816b0dbe12ac3d64009800e020406e804700060014082817307a20bec02180fc800300142b8817700f204140ae80030002007c004802102660b9428f85cd0f261eba010c0dd0002034a00fc009000a04142b8801f0976084406c401f8656005c00480050ae205740bb8105000e01e407e8021003e004c183854b0666063414d4021865603f407f80dd000e0abc20d80091b5e00040d98021059e00f2010c32b01fa03740048daf055e0004002807900de0094220802101ea04aa012c0050ae232f46b6818d04250086002806f001e016c01c401f865600142b882c905ca004c07e828d01aa12ea009c0050ae2) (ReplayFast.packedGroup 4 0x1d04012803b00220bd43d785a90b0e002c00780190c4a004c01980430169003e001800d006a1ba439c84cd095604d41e1869a801b000c02380568013000c4d489610206184c0a040018002003400788fe80070374023804d001227c400180470046132c058844f0076013c33687af006e1bb43568029005e012c04e807900c603fc09c813f0796101c01f89b91406050c161820f12de067c4ca4029807a31ec0294003808e00ec0b2845701ba0024028804d13e2013c266802300521bb436986ad00a600bc04e89e50046080c020894d00062442029c00d0bb2145c4cf405198f6039401e804d009e27c426680230095013e19b89b880030004027400582ea0012026c00101d5012e0e0800480930234002404580fe0012021c0010a020012020ccf3000900fe00080b8807b0584002403b8002089a01cc0010445009e0138004806f34c400240359aa20012018cd99000900be6b080048057363400240299a260012012cca30009008e05e800480430294002401f800226d200dc0011295006600089fe802f00042d7401580022642009c00112d90046000890e801f0964002400d84b60012005c00113c500260008a18800b011c002400786de00ca002c0010a25000e03680328003037404d8003000e002400281690ae20574082800101ca)) (q (ReplayFast.packedGroup 3 0x19b417a87af0a460014004832d040624c40038345002e23fc00084ff0afa15fc010813f005a009c20e83028013000c17a80050b0e1a5400e800d004631ec47f8001046224c400780e500f202044d480090832067c66b400f801a008c2668045009600ac17982ed0d9e1b4438486e1040e0f0c0a2400580061a544bb87af0c12000c0068d390dd61aac370801d0232012407280810c6e00142ea86628017007c001801d001a008c2668337006a1bb462086d30e221ab43a08025001e005401d80110cda31ec003800b0036010c02583cd00620d44201809d05de018c11780ff01160192007c003003a0cdc00680351882) (ReplayFast.packedGroup 0 0x11c00080dd00990006023800b000600e400180b10d2a003401184cd02ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23755 : (runProg 6 (evenMask 217) (s23755,get4 s23755 0) p23755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h63 h64 h72 h76 h78 h80 h84 h88 h103 h108 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4366 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5850 u124 124),Z1114,Z1114⟩,⟨Z1996,(R (R Z7665 u40 40) u88 88),Z1996,Z1996⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z164 u20 20),(R (R Z4856 u72 72) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1328,Z6200,Z1328,Z1328⟩,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z3207 u128 128)⟩,⟨⟨(R u12 Z462 12),(R (R Z5472 u63 63) u127 127),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1489 93),(R Z6616 u40 40),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2516 113),Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5682 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z7160,Z1763,Z1763⟩,(R u113 Z2719 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z5902,Z1151,Z1151⟩,⟨(R u109 Z2122 109),(R Z7771 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2989⟩,⟨⟨Z251,(R (R (R Z4903 u63 63) u72 72) u127 127),Z251,Z251⟩,⟨Z1359,Z6284,Z1359,Z1359⟩,(R u109 (R Z2328 u77 77) 109),Z3317⟩,⟨⟨Z550,Z5527,Z550,Z550⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z6740 u40 40),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u113 Z2552 113),Z3566⟩,⟨⟨Z954,(R (R Z5724 u63 63) u127 127),Z954,Z954⟩,⟨Z1834,(R Z7320 u88 88),Z1834,Z1834⟩,Z2774,Z3795⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4707 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),Z6020,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u108 Z2174 108),Z3045⟩,⟨⟨Z316,(R Z5255 u124 124),Z316,Z316⟩,⟨Z1400,(R Z6456 u88 88),Z1400,Z1400⟩,(R u109 (R u78 Z2365 78) 109),Z3368⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5564 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1581 93),(R Z6861 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2591 49),Z3614⟩,⟨⟨(R u84 Z1017 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1859 108),Z7386,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2820,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1224 u20 20),Z6108,(R Z1224 u20 20),(R Z1224 u20 20)⟩,(R u108 Z2219 108),(R u64 Z3070 64)⟩,⟨⟨(R Z374 u16 16),(R (R Z5297 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u12 Z1432 12),Z6536,(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u49 Z2490 49),Z3434⟩,⟨⟨(R u80 Z755 80),(R (R Z5607 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7060 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2652 u20 20),Z3672⟩,⟨⟨Z1042,(R (R Z5810 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1956,(R Z7576 u88 88),Z1956,Z1956⟩,(R u64 Z2858 64),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4418 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,(R (R Z5859 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2067,(R Z7706 u40 40),Z2067,Z2067⟩,Z2946⟩,⟨⟨Z194,(R (R (R Z4867 u63 63) u72 72) u127 127),Z194,Z194⟩,⟨Z1337,Z6228,Z1337,Z1337⟩,(R u45 Z2302 45),(R u64 Z3276 64)⟩,⟨⟨(R u78 Z502 78),Z5499,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),Z6660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2523 49),Z3528⟩,⟨⟨(R Z906 u20 20),(R Z5695 u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1788,(R Z7207 u40 40),Z1788,Z1788⟩,Z2742,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4577 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,Z5960,Z1160,Z1160⟩,⟨Z2144,Z7789,Z2144,Z2144⟩,(R Z2994 u124 124)⟩,⟨⟨Z270,Z5230,Z270,Z270⟩,⟨Z1368,(R Z6372 u40 40),Z1368,Z1368⟩,(R u45 Z2332 45),Z3325⟩,⟨⟨Z556,Z5537,Z556,Z556⟩,⟨(R u93 Z1533 93),(R Z6798 u40 40),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨(R Z960 u20 20),(R (R Z5737 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,(R (R Z7335 u40 40) u88 88),Z1847,Z1847⟩,Z2780,Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4718 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),Z6040,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u108 Z2178 108),(R Z3049 u124 124)⟩,⟨⟨Z340,(R Z5265 u124 124),Z340,Z340⟩,⟨Z1410,(R Z6476 u88 88),Z1410,Z1410⟩,(R u45 Z2393 45),Z3382⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5582,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1593 93),(R Z6951 u40 40),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2605 113),Z3618⟩,⟨⟨(R u84 Z1024 84),(R Z5783 u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1867,(R (R Z7504 u40 40) u88 88),Z1867,Z1867⟩,(R (R Z2837 u103 103) u127 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4823 u72 72) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1267 29),Z6128,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u108 Z2223 108),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5306 u63 63) u127 127),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u84 Z1450 84),Z6556,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2499 49),Z3462⟩,⟨⟨(R u80 Z759 80),Z5645,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1733,(R Z7107 u88 88),Z1733,Z1733⟩,(R u84 Z2661 84),Z3680⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,(R Z7610 u40 40),Z1962,Z1962⟩,(R Z2887 u128 128),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z5866 u124 124),Z1140,Z1140⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7733 u40 40),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2959⟩,⟨⟨(R u65 Z226 65),(R (R Z4886 u72 72) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,Z6252,Z1347,Z1347⟩,(R u109 Z2313 109),(R u64 Z3280 64)⟩,⟨⟨Z512,(R (R (R Z5507 u63 63) u124 124) u127 127),Z512,Z512⟩,⟨(R u29 Z1502 29),Z6680,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2527 49),Z3540⟩,⟨⟨(R u84 Z922 84),(R (R Z5704 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1813 u103 103),(R Z7257 u40 40),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2762,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,(R Z5984 u88 88),Z1172,Z1172⟩,⟨Z2156,(R Z7813 u40 40),Z2156,Z2156⟩,(R Z2998 u124 124)⟩,⟨⟨(R u78 Z291 78),(R (R Z5234 u63 63) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1380,Z6416,Z1380,Z1380⟩,(R u109 Z2357 109),Z3339⟩,⟨⟨(R Z561 u76 76),(R (R Z5541 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,(R Z6826 u88 88),Z1553,Z1553⟩,(R u49 Z2576 49),Z3585⟩,⟨⟨(R u84 Z969 84),(R Z5747 u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1851,(R Z7345 u40 40),Z1851,Z1851⟩,Z2785,Z3825⟩⟩,⟨⟨⟨Z88,(R (R (R Z4728 u63 63) u124 124) u127 127),Z88,Z88⟩,⟨Z1209,Z6064,Z1209,Z1209⟩,Z2203,Z3054⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5284 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1414,Z6496,Z1414,Z1414⟩,(R u109 Z2412 109),Z3394⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5587,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1627 u16 16),Z6990,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2615 113),Z3633⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z5787 u63 63) u124 124) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1880 45),(R Z7540 u40 40),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2841,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4828 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z6148,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2241,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5312 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z6572 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2508 113),Z3467⟩,⟨⟨(R u80 Z813 80),(R (R Z5652 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1737,Z7122,Z1737,Z1737⟩,(R u84 Z2673 84),Z3708⟩,⟨⟨Z1095,(R (R (R (R Z5836 u63 63) u103 103) u124 124) u127 127),Z1095,Z1095⟩,⟨Z1968,(R Z7637 u88 88),Z1968,Z1968⟩,(R (R Z2891 u88 88) u128 128),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4502 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5870 u63 63) u124 124) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z7746 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2967⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,(R Z6264 u40 40),Z1354,Z1354⟩,(R u109 Z2320 109),(R u64 Z3284 64)⟩,⟨⟨(R u12 Z518 12),Z5522,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),Z6692,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2532 49),Z3547⟩,⟨⟨Z927,Z5713,Z927,Z927⟩,⟨Z1818,Z7281,Z1818,Z1818⟩,Z2769,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4700 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,(R Z6000 u40 40),Z1191,Z1191⟩,⟨(R u108 Z2165 108),Z7844,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3015⟩,⟨⟨Z302,(R (R Z5246 u63 63) u127 127),Z302,Z302⟩,⟨Z1393,Z6436,Z1393,Z1393⟩,(R u109 Z2361 109),Z3357⟩,⟨⟨(R u12 Z567 12),(R (R Z5558 u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),(R Z6848 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2587 49),Z3593⟩,⟨⟨Z979,(R (R (R Z5751 u63 63) u124 124) u127 127),Z979,Z979⟩,⟨(R u108 Z1855 108),(R Z7362 u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2810,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4781 u72 72) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1217,Z6088,Z1217,Z1217⟩,(R Z2213 u44 44),Z3061⟩,⟨⟨Z354,(R Z5290 u103 103),Z354,Z354⟩,⟨Z1420,Z6516,Z1420,Z1420⟩,(R u108 (R u80 Z2468 80) 108),Z3401⟩,⟨⟨(R Z745 u16 16),Z5601,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7029,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2628,Z3649⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5801 u63 63) u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1943,(R Z7544 u40 40),Z1943,Z1943⟩,(R u64 Z2849 64),(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4839 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z6172,Z1307,Z1307⟩,(R u108 Z2279 108),Z3183⟩,⟨⟨(R u65 Z447 65),(R Z5451 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z6592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5669 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R Z7146 u40 40),Z1759,Z1759⟩,Z2705,Z3719⟩,⟨⟨Z1107,(R (R Z5846 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1975,(R (R Z7652 u40 40) u88 88),Z1975,Z1975⟩,(R u49 Z2908 49),Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4380,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1117,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1117,Z1117⟩,⟨(R Z1999 u40 40),(R Z7680 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1329,(R Z6204 u40 40),Z1329,Z1329⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z3208 u128 128)⟩,⟨⟨(R u12 Z475 12),(R (R Z5480 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),(R Z6620 u40 40),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2518 113),Z3505⟩,⟨⟨Z883,(R (R (R Z5686 u63 63) u103 103) u127 127),Z883,Z883⟩,⟨Z1765,Z7165,Z1765,Z1765⟩,(R u113 Z2720 113),Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z5910,Z1154,Z1154⟩,⟨(R u109 Z2128 109),(R Z7772 u40 40),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2990⟩,⟨⟨Z259,Z5217,Z259,Z259⟩,⟨Z1360,Z6288,Z1360,Z1360⟩,Z2329,Z3318⟩,⟨⟨Z551,(R Z5529 u124 124),Z551,Z551⟩,⟨(R u93 Z1530 93),(R Z6756 u40 40),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2553 113),Z3568⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z7324 u40 40),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z2775,Z3797⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4708 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),Z6024,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u108 Z2175 108),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z320,Z5256,Z320,Z320⟩,⟨Z1406,(R Z6460 u88 88),Z1406,Z1406⟩,(R u45 Z2383 45),Z3372⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z5565 u63 63) u103 103) u127 127),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z6876,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2602 113),Z3615⟩,⟨⟨(R u84 Z1018 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1861 108),Z7390,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2834 u103 103) u127 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4815 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1226 u20 20),Z6120,(R Z1226 u20 20),(R Z1226 u20 20)⟩,(R u108 Z2220 108),(R Z3076 u44 44)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5298,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1435 u20 20),(R Z6540 u40 40),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u49 Z2493 49),Z3437⟩,⟨⟨(R u80 Z756 80),(R Z5627 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7087 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2653 u20 20),Z3675⟩,⟨⟨(R u29 Z1044 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R Z7589 u40 40),Z1957,Z1957⟩,Z2867,(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4420 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R (R Z5861 u63 63) u124 124) u127 127),Z1128,Z1128⟩,⟨Z2068,(R Z7709 u40 40),Z2068,Z2068⟩,Z2952⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z6244,Z1342,Z1342⟩,(R u45 Z2304 45),(R u64 Z3277 64)⟩,⟨⟨(R u78 Z503 78),(R (R Z5502 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1497 93),Z6664,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2524 49),Z3531⟩,⟨⟨(R Z907 u20 20),(R (R Z5697 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,(R (R Z7230 u40 40) u88 88),Z1789,Z1789⟩,Z2743,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4588 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,Z5964,Z1165,Z1165⟩,⟨Z2145,(R Z7805 u40 40),Z2145,Z2145⟩,(R Z2995 u124 124)⟩,⟨⟨(R u78 Z281 78),Z5231,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1369,(R Z6404 u88 88),Z1369,Z1369⟩,(R u45 Z2334 45),Z3333⟩,⟨⟨Z557,Z5538,Z557,Z557⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6810 u40 40),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2557 113),Z3574⟩,⟨⟨Z962,(R (R Z5742 u63 63) u127 127),Z962,Z962⟩,⟨Z1848,(R Z7338 u88 88),Z1848,Z1848⟩,Z2781,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4720 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z6052,Z1203,Z1203⟩,Z2182,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z343,(R (R Z5267 u63 63) u127 127),Z343,Z343⟩,⟨Z1411,(R Z6480 u88 88),Z1411,Z1411⟩,(R u45 Z2395 45),Z3385⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5583 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1604 u127 127),(R Z6963 u40 40),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2612 113),Z3619⟩,⟨⟨(R u84 Z1025 84),Z5784,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1871,(R Z7514 u40 40),Z1871,Z1871⟩,(R (R Z2838 u103 103) u127 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4824 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z6132,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 Z2224 108),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z406,(R (R Z5309 u63 63) u127 127),Z406,Z406⟩,⟨(R (R Z1462 u76 76) u124 124),Z6560,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2505 49),Z3463⟩,⟨⟨(R Z776 u77 77),(R (R Z5646 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1734,(R (R Z7110 u40 40) u88 88),Z1734,Z1734⟩,(R u84 Z2664 84),Z3682⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,Z7625,Z1963,Z1963⟩,(R (R Z2888 u88 88) u128 128),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4482 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5867 u63 63) u124 124) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7742 u40 40),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2962⟩,⟨⟨(R u65 Z227 65),(R Z4887 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z6256,Z1348,Z1348⟩,(R u109 Z2315 109),(R u64 Z3281 64)⟩,⟨⟨(R u12 Z515 12),(R (R Z5508 u63 63) u127 127),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1504 29),Z6681,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2528 49),Z3542⟩,⟨⟨(R u84 Z923 84),(R Z5705 u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1814 u103 103),(R Z7266 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2763,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4670 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,Z5988,Z1186,Z1186⟩,⟨(R Z2158 u44 44),(R Z7815 u40 40),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2999⟩,⟨⟨(R u78 Z293 78),Z5240,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1381,(R Z6420 u40 40),Z1381,Z1381⟩,(R u109 Z2358 109),Z3351⟩,⟨⟨(R Z562 u76 76),Z5547,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),(R Z6831 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2577 49),Z3586⟩,⟨⟨(R u84 Z970 84),Z5748,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u108 Z1852 108),Z7350,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2787,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4730 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1210,Z6068,Z1210,Z1210⟩,Z2205,Z3056⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5287 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),Z6500,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2421 109),Z3395⟩,⟨⟨(R u78 Z715 78),Z5593,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u80 Z1638 80),(R Z6993 u40 40),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2616 113),Z3639⟩,⟨⟨(R u84 Z1035 84),(R (R Z5788 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1906 109),(R Z7541 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2844,Z3889⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4831 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z6156,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u108 Z2269 108),Z3158⟩,⟨⟨(R u65 Z440 65),Z5426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z6580,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2509 113),Z3488⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5658,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1749,Z7125,Z1749,Z1749⟩,(R Z2675 u124 124),Z3710⟩,⟨⟨Z1096,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1096,Z1096⟩,⟨Z1969,(R Z7640 u88 88),Z1969,Z1969⟩,(R (R Z2892 u88 88) u128 128),(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4510 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R (R Z5871 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2107,Z7757,Z2107,Z2107⟩,Z2968⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4900 u63 63) u72 72) u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1355,Z6272,Z1355,Z1355⟩,(R u109 Z2322 109),(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨(R u12 Z519 12),Z5523,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1526 u14 14),Z6696,(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R u113 Z2549 113),Z3550⟩,⟨⟨Z934,Z5715,Z934,Z934⟩,⟨Z1821,Z7285,Z1821,Z1821⟩,Z2771,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1192,Z6008,Z1192,Z1192⟩,⟨(R u108 Z2166 108),Z7846,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3021 u63 63)⟩,⟨⟨Z308,Z5247,Z308,Z308⟩,⟨Z1394,Z6440,Z1394,Z1394⟩,(R u109 (R u78 Z2362 78) 109),Z3359⟩,⟨⟨(R u12 Z568 12),(R Z5561 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1565 29),(R Z6857 u40 40),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2588 49),Z3595⟩,⟨⟨Z980,(R (R Z5752 u63 63) u127 127),Z980,Z980⟩,⟨Z1856,(R Z7371 u40 40),Z1856,Z1856⟩,(R Z2811 u63 63),Z3855⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1221,Z6092,Z1221,Z1221⟩,(R Z2214 u44 44),(R u64 Z3063 64)⟩,⟨⟨Z356,(R (R (R Z5291 u63 63) u103 103) u127 127),Z356,Z356⟩,⟨(R u12 Z1423 12),Z6520,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u108 (R u80 Z2474 80) 108),Z3403⟩,⟨⟨(R Z746 u16 16),Z5603,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7045 u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2649,Z3651⟩,⟨⟨(R u84 Z1039 84),(R (R Z5806 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1948 u40 40),Z7559,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u64 Z2851 64),(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4848 u63 63) u72 72) u127 127),Z139,Z139⟩,⟨Z1321,Z6184,Z1321,Z1321⟩,(R u108 (R Z2290 u76 76) 108),Z3202⟩,⟨⟨(R u65 Z452 65),(R (R Z5453 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z6596,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5671 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,(R Z7148 u40 40),Z1760,Z1760⟩,(R u113 Z2708 113),Z3724⟩,⟨⟨Z1108,(R Z5847 u124 124),Z1108,Z1108⟩,⟨Z1976,(R (R Z7662 u40 40) u88 88),Z1976,Z1976⟩,(R u113 Z2921 113),Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4390 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,(R (R Z5852 u63 63) u127 127),Z1118,Z1118⟩,⟨(R Z2000 u40 40),(R Z7689 u40 40),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u84 Z183 84),(R Z4862 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1330,Z6212,Z1330,Z1330⟩,(R u45 Z2298 45),Z3209⟩,⟨⟨(R u78 Z491 78),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1492 93),(R Z6624 u40 40),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2521 113),Z3506⟩,⟨⟨Z901,(R (R Z5692 u63 63) u127 127),Z901,Z901⟩,⟨Z1770,Z7170,Z1770,Z1770⟩,(R u113 Z2726 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4550 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,(R Z5922 u40 40),Z1155,Z1155⟩,⟨Z2133,(R Z7773 u40 40),Z2133,Z2133⟩,Z2991⟩,⟨⟨Z263,(R (R Z5221 u63 63) u127 127),Z263,Z263⟩,⟨Z1364,(R Z6369 u40 40),Z1364,Z1364⟩,(R u45 Z2330 45),Z3319⟩,⟨⟨Z554,(R (R Z5531 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1531 93),Z6768,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2554 113),Z3569⟩,⟨⟨(R Z958 u20 20),(R Z5735 u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1845,Z7326,Z1845,Z1845⟩,Z2776,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4709 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),Z6032,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u108 Z2176 108),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z321,(R (R Z5257 u63 63) u127 127),Z321,Z321⟩,⟨Z1407,(R (R Z6464 u40 40) u88 88),Z1407,Z1407⟩,(R u45 Z2384 45),Z3373⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5580 u63 63) u127 127),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1590 93),(R Z6893 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2603 113),Z3616⟩,⟨⟨(R u84 Z1019 84),Z5781,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1862 108),(R Z7493 u40 40),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z2835 u127 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4816 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,(R Z6123 u88 88),Z1254,Z1254⟩,(R u108 Z2221 108),Z3105⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5300 u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u84 Z1441 84),Z6548,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2494 49),Z3439⟩,⟨⟨(R u80 Z757 80),Z5633,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1712,(R Z7095 u88 88),Z1712,Z1712⟩,(R Z2654 u20 20),Z3677⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5815 u63 63) u124 124) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z7597 u40 40),Z1960,Z1960⟩,Z2869,(R (R Z4038 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,(R (R Z5862 u63 63) u127 127),Z1131,Z1131⟩,⟨Z2070,(R Z7710 u40 40),Z2070,Z2070⟩,Z2956⟩,⟨⟨Z218,(R (R (R Z4880 u72 72) u103 103) u124 124),Z218,Z218⟩,⟨Z1343,(R Z6247 u88 88),Z1343,Z1343⟩,(R u45 Z2306 45),(R u64 Z3278 64)⟩,⟨⟨(R u78 Z504 78),(R Z5503 u124 124),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6668,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2525 49),Z3533⟩,⟨⟨(R u84 Z920 84),(R Z5699 u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1791,(R Z7240 u40 40),Z1791,Z1791⟩,Z2754,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4638 u103 103) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5968,Z1167,Z1167⟩,⟨Z2153,(R Z7806 u40 40),Z2153,Z2153⟩,(R Z2996 u124 124)⟩,⟨⟨(R u78 Z282 78),(R Z5232 u124 124),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1370,Z6408,Z1370,Z1370⟩,(R u45 Z2335 45),Z3335⟩,⟨⟨(R Z559 u76 76),(R Z5539 u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z6821 u40 40) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨(R u84 Z967 84),(R Z5744 u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u108 Z1849 108),(R Z7340 u88 88),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2782,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4722 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1204,(R Z6056 u88 88),Z1204,Z1204⟩,Z2187,(R Z3051 u127 127)⟩,⟨⟨(R Z347 u72 72),(R (R Z5276 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1412,(R Z6484 u88 88),Z1412,Z1412⟩,(R u45 Z2397 45),Z3392⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z5585 u63 63) u124 124) u127 127),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1606,(R (R Z6974 u40 40) u88 88),Z1606,Z1606⟩,(R u113 Z2613 113),Z3620⟩,⟨⟨(R u84 Z1029 84),(R (R Z5785 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1873 45),(R Z7523 u40 40),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z2839 u103 103) u127 127),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z6136,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 Z2225 108),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u1 Z408 1),(R Z5310 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z6564,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2506 113),Z3464⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5649 u63 63) u127 127),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1735,(R Z7116 u88 88),Z1735,Z1735⟩,Z2666,Z3684⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,(R Z7634 u88 88),Z1966,Z1966⟩,(R Z2889 u88 88),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R (R Z5868 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7744 u40 40),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2964⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z6260,Z1349,Z1349⟩,(R u109 Z2316 109),(R u64 Z3282 64)⟩,⟨⟨(R u12 Z516 12),(R (R Z5520 u63 63) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1505 29),Z6683,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2530 49),Z3545⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5706 u63 63) u124 124) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1815,(R Z7270 u40 40),Z1815,Z1815⟩,Z2764,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4697 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,Z5992,Z1187,Z1187⟩,⟨(R Z2159 u44 44),Z7835,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3003⟩,⟨⟨(R Z296 u72 72),(R Z5244 u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,Z6428,Z1383,Z1383⟩,(R u109 (R u78 Z2359 78) 109),Z3352⟩,⟨⟨(R Z563 u76 76),(R (R Z5550 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),Z6837,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2578 49),Z3589⟩,⟨⟨(R u84 Z971 84),(R (R Z5749 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u108 Z1853 108),Z7351,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2797,Z3843⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4732 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1211,(R Z6072 u40 40),Z1211,Z1211⟩,Z2209,(R u64 Z3057 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5288 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1417,(R Z6504 u40 40),Z1417,Z1417⟩,Z2435,Z3397⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5595 u124 124),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z7001 u40 40),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2617 113),Z3642⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z5791 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1920 u103 103),(R Z7542 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u64 Z2845 64),Z3892⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4835 u72 72) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z6160,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u108 Z2270 108),(R u64 Z3169 64)⟩,⟨⟨(R u65 Z441 65),Z5441,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z6584,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),Z3489⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5660 u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1751,(R Z7129 u40 40),Z1751,Z1751⟩,Z2681,Z3713⟩,⟨⟨Z1098,(R Z5844 u124 124),Z1098,Z1098⟩,⟨Z1972,(R Z7641 u88 88),Z1972,Z1972⟩,Z2893,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4512 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R (R (R Z5872 u63 63) u124 124) u127 127),Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z7761,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2978⟩,⟨⟨Z247,(R (R Z4901 u72 72) u124 124),Z247,Z247⟩,⟨Z1356,Z6276,Z1356,Z1356⟩,(R u109 Z2323 109),(R u64 (R Z3289 u63 63) 64)⟩,⟨⟨(R u12 Z522 12),(R Z5524 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),Z6704,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2550 113),Z3563⟩,⟨⟨Z936,(R (R Z5716 u63 63) u127 127),Z936,Z936⟩,⟨Z1822,Z7290,Z1822,Z1822⟩,Z2772,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4705 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z6012,Z1193,Z1193⟩,Z2172,Z3023⟩,⟨⟨Z309,Z5253,Z309,Z309⟩,⟨Z1395,Z6444,Z1395,Z1395⟩,(R u109 Z2363 109),Z3361⟩,⟨⟨(R u12 Z573 12),(R Z5562 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1567 29),(R Z6859 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2589 49),Z3602⟩,⟨⟨Z981,(R (R Z5760 u63 63) u127 127),Z981,Z981⟩,⟨Z1857,(R Z7375 u40 40),Z1857,Z1857⟩,(R Z2812 u63 63),Z3857⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4808 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1222 u20 20),Z6096,(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u108 Z2217 108),(R u64 Z3065 64)⟩,⟨⟨Z359,(R Z5295 u124 124),Z359,Z359⟩,⟨(R u12 Z1425 12),Z6524,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u80 Z2476 80),Z3432⟩,⟨⟨(R Z747 u16 16),(R Z5605 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7056 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2650 u20 20),Z3656⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z5808 u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1951,(R Z7567 u88 88),Z1951,Z1951⟩,Z2853,(R Z4006 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4849 u72 72),Z141,Z141⟩,⟨Z1322,(R Z6188 u88 88),Z1322,Z1322⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z3205 u128 128)⟩,⟨⟨(R Z455 u77 77),Z5459,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1486 93),(R Z6608 u40 40),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5675,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R Z7149 u40 40),Z1761,Z1761⟩,(R u113 Z2713 113),Z3733⟩,⟨⟨Z1109,Z5848,Z1109,Z1109⟩,⟨Z1989,(R (R Z7663 u40 40) u88 88),Z1989,Z1989⟩,(R u113 Z2927 113),(R Z4358 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4406,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R (R Z5856 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z2001 u40 40),(R Z7697 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2942⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4865 u72 72) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,Z6224,Z1335,Z1335⟩,(R u45 Z2299 45),(R u64 Z3275 64)⟩,⟨⟨(R u78 Z492 78),(R (R Z5498 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1493 93),Z6656,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2522,Z3527⟩,⟨⟨(R Z904 u20 20),Z5693,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1782,(R Z7180 u40 40),Z1782,Z1782⟩,Z2734,Z3741⟩⟩,⟨⟨⟨Z35,(R (R Z4552 u63 63) u127 127),Z35,Z35⟩,⟨Z1158,Z5942,Z1158,Z1158⟩,⟨Z2136,(R Z7774 u40 40),Z2136,Z2136⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z269 u14 14),Z5224,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1367,(R Z6371 u40 40),Z1367,Z1367⟩,(R u45 Z2331 45),Z3320⟩,⟨⟨Z555,(R Z5534 u103 103),Z555,Z555⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6771 u40 40),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2555 113),Z3570⟩,⟨⟨(R Z959 u20 20),Z5736,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u108 Z1846 108),(R Z7332 u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2778,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4711 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),Z6036,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u108 Z2177 108),(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z323,(R Z5260 u103 103),Z323,Z323⟩,⟨Z1408,(R Z6472 u88 88),Z1408,Z1408⟩,(R u45 Z2386 45),Z3375⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5581 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z6924 u40 40),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2604 113),Z3617⟩,⟨⟨(R u84 Z1023 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u108 Z1864 108),(R Z7501 u88 88),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2836 u103 103),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4821 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z6124 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 Z2222 108),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5302 u63 63) u127 127),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u84 Z1444 84),Z6552,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2495 49),Z3460⟩,⟨⟨(R u80 Z758 80),(R Z5644 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,(R Z7099 u40 40),Z1723,Z1723⟩,Z2660,Z3679⟩,⟨⟨(R u93 Z1076 93),(R (R Z5816 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,(R Z7608 u40 40),Z1961,Z1961⟩,Z2872,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4466 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R (R Z5865 u63 63) u127 127),Z1139,Z1139⟩,⟨Z2073,Z7725,Z2073,Z2073⟩,Z2958⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,(R Z6248 u88 88),Z1344,Z1344⟩,(R u45 Z2312 45),(R u64 Z3279 64)⟩,⟨⟨(R Z509 u76 76),(R (R Z5505 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),Z6676,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2526 49),Z3536⟩,⟨⟨(R u84 Z921 84),(R (R Z5701 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1812 u103 103),(R Z7249 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2757,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4642 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1169,Z5980,Z1169,Z1169⟩,⟨Z2154,(R Z7810 u40 40),Z2154,Z2154⟩,Z2997⟩,⟨⟨(R u78 Z290 78),Z5233,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1374,Z6412,Z1374,Z1374⟩,(R u45 Z2337 45),Z3337⟩,⟨⟨(R Z560 u76 76),Z5540,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6824 u88 88),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2575,Z3578⟩,⟨⟨(R u84 Z968 84),(R (R Z5746 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1850,(R Z7341 u88 88),Z1850,Z1850⟩,Z2783,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4726 u63 63) u124 124) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,Z6060,Z1205,Z1205⟩,Z2189,(R u64 Z3053 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5280,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1413,(R Z6488 u88 88),Z1413,Z1413⟩,(R u109 Z2409 109),Z3393⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5586 u63 63) u127 127),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u64 Z1624 64),(R Z6984 u40 40),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2614 113),Z3632⟩,⟨⟨(R u84 Z1030 84),(R Z5786 u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1879 45),(R Z7531 u40 40),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2840,Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4827 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R Z6140 u40 40),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2235,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z429,(R (R (R Z5311 u63 63) u124 124) u127 127),Z429,Z429⟩,⟨(R u29 Z1470 29),(R Z6569 u40 40),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2507 113),Z3465⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z5651 u63 63) u124 124) u127 127),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1736,(R Z7120 u40 40),Z1736,Z1736⟩,(R u84 Z2667 84),Z3697⟩,⟨⟨Z1091,(R (R Z5835 u103 103) u124 124),Z1091,Z1091⟩,⟨Z1967,(R (R Z7635 u40 40) u88 88),Z1967,Z1967⟩,(R (R Z2890 u88 88) u128 128),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),(R Z5869 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2082 u72 72),(R Z7745 u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2965⟩,⟨⟨(R u65 Z233 65),(R (R Z4895 u72 72) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R Z6261 u40 40),Z1353,Z1353⟩,(R u109 Z2319 109),(R u64 Z3283 64)⟩,⟨⟨(R u12 Z517 12),Z5521,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1507 29),Z6684,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2531 49),Z3546⟩,⟨⟨(R u84 Z925 84),(R (R Z5707 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1817 u103 103),Z7280,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2768,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4698 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,Z5996,Z1190,Z1190⟩,⟨(R u108 Z2164 108),Z7840,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3009⟩,⟨⟨Z300,Z5245,Z300,Z300⟩,⟨Z1392,Z6432,Z1392,Z1392⟩,(R u109 Z2360 109),Z3353⟩,⟨⟨Z564,Z5554,Z564,Z564⟩,⟨(R u29 Z1556 29),(R Z6840 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨(R u84 Z972 84),(R Z5750 u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1854,(R Z7354 u40 40),Z1854,Z1854⟩,Z2803,Z3850⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4772 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1215,Z6080,Z1215,Z1215⟩,(R Z2212 u44 44),(R u64 Z3059 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z5289 u103 103) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u12 Z1419 12),Z6512,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3399⟩,⟨⟨Z724,(R (R Z5597 u63 63) u127 127),Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7011 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2626,Z3644⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1924,(R Z7543 u40 40),Z1924,Z1924⟩,Z2847,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4836 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,Z6164,Z1304,Z1304⟩,(R u108 Z2273 108),(R u64 Z3170 64)⟩,⟨⟨(R u65 Z446 65),Z5449,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),Z6588,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2511 113),Z3491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5662 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z7137 u40 40),Z1756,Z1756⟩,(R u49 Z2682 49),Z3718⟩,⟨⟨Z1101,Z5845,Z1101,Z1101⟩,⟨Z1973,(R (R Z7644 u40 40) u88 88),Z1973,Z1973⟩,(R u49 Z2895 49),(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4542 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1149,Z5886,Z1149,Z1149⟩,⟨(R u109 Z2121 109),(R Z7770 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2979⟩,⟨⟨Z250,(R (R (R (R Z4902 u63 63) u72 72) u124 124) u127 127),Z250,Z250⟩,⟨Z1357,Z6280,Z1357,Z1357⟩,(R u109 Z2325 109),(R u64 Z3290 64)⟩,⟨⟨Z528,Z5526,Z528,Z528⟩,⟨(R u93 Z1528 93),(R Z6723 u40 40),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2551 113),Z3564⟩,⟨⟨Z953,(R Z5722 u124 124),Z953,Z953⟩,⟨Z1828,(R Z7312 u40 40),Z1828,Z1828⟩,Z2773,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4706 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1194,Z6016,Z1194,Z1194⟩,(R u108 Z2173 108),(R Z3025 u63 63)⟩,⟨⟨Z310,Z5254,Z310,Z310⟩,⟨Z1396,(R Z6452 u88 88),Z1396,Z1396⟩,(R u109 (R u78 Z2364 78) 109),Z3363⟩,⟨⟨(R u12 Z579 12),(R (R Z5563 u103 103) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1580 93),(R Z6860 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2590 49),Z3613⟩,⟨⟨Z988,(R (R (R Z5767 u63 63) u103 103) u127 127),Z988,Z988⟩,⟨(R u108 Z1858 108),Z7385,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2817,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4810 u72 72) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1223 u20 20),Z6104,(R Z1223 u20 20),(R Z1223 u20 20)⟩,(R u108 Z2218 108),Z3067⟩,⟨⟨Z365,Z5296,Z365,Z365⟩,⟨(R u12 Z1429 12),Z6528,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u108 (R u80 Z2479 80) 108),Z3433⟩,⟨⟨(R Z748 u16 16),Z5606,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7057,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2651 u20 20),Z3671⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5809,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1954,(R (R Z7570 u40 40) u88 88),Z1954,Z1954⟩,(R u64 Z2855 64),(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4854 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1323,Z6196,Z1323,Z1323⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R Z3206 u128 128)⟩,⟨⟨Z459,(R (R Z5463 u63 63) u127 127),Z459,Z459⟩,⟨(R u93 Z1488 93),(R Z6612 u40 40),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2515 113),Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5679 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R Z7150 u40 40),Z1762,Z1762⟩,(R u113 Z2714 113),Z3735⟩,⟨⟨Z1111,(R (R Z5849 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1994,(R (R Z7664 u40 40) u88 88),Z1994,Z1994⟩,(R u113 Z2928 113),Z4362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23755 ok23755)
